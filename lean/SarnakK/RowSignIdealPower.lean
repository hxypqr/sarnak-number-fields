module

public import SarnakK.RowSignProduct
public import SarnakK.PrefixBridgeCount
public import SarnakK.PrimeOnly

/-!
# A uniform bound for proper ideal powers in the principal Mangoldt sum
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw UniqueFactorizationMonoid
variable {K : Type} [Field K] [NumberField K]

/-- A nonzero Mangoldt weight off the prime elements is supported
on a high power of a single prime ideal. -/
theorem proper_power {x : 𝓞 K} (hx : ¬ Prime (Ideal.span {x}))
    (hΛ : principalMangoldt x ≠ 0) :
    ∃ P : Ideal (𝓞 K), ∃ k : ℕ, 2 ≤ P.absNorm ∧ 2 ≤ k ∧
      Ideal.span {x} = P^k ∧ principalMangoldt x = Real.log (P.absNorm:ℝ) := by
  have hx' : x ≠ 0 := by
    intro h
    exact hΛ (by simp [principalMangoldt,h])
  let s := principalFactors x
  have hc : s.toFinset.card = 1 := by
    by_contra h
    apply hΛ
    simp only [principalMangoldt,ite_eq_right hx']
    rw [ite_eq_right h]
  obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hc
  have hmem : P ∈ s := Multiset.mem_toFinset.mp (by rw [hP]; simp)
  have hp : Prime P := prime_of_normalized_factor P hmem
  have hpf : s = Multiset.replicate s.card P := by
    refine Multiset.eq_replicate_of_mem fun q hq => ?_
    have hq' := Multiset.mem_toFinset.mpr hq
    rw [hP,Finset.mem_singleton] at hq'
    exact hq'
  have he : Ideal.span {x} = P^s.card := by
    have h : s.prod = Ideal.span {x} :=
      Ideal.prod_normalizedFactors_eq_self (mt Ideal.span_singleton_eq_bot.mp hx')
    exact h.symm.trans ((congrArg Multiset.prod hpf).trans (Multiset.prod_replicate _ _))
  refine ⟨P,s.card,?_,?_,he,?_⟩
  · have h₀ := mt Ideal.absNorm_eq_zero_iff.mp (show P ≠ ⊥ by rw [← Ideal.zero_eq_bot]; exact hp.ne_zero)
    have h₁ := mt Ideal.absNorm_eq_one_iff.mp (Ideal.isPrime_of_prime hp).ne_top
    omega
  · have h₀ : 0 < s.card := Multiset.card_pos.mpr (fun h => by simp [h] at hmem)
    have h₁ : s.card ≠ 1 := by
      intro h
      rw [h,pow_one] at he
      exact hx (he.symm ▸ hp)
    omega
  simp only [principalMangoldt,ite_eq_right hx']
  rw [ite_eq_left hc]
  change ∑ I ∈ s.toFinset, Real.log (I.absNorm:ℝ) = _
  rw [hP,Finset.sum_singleton]

theorem proper_power_bounds {X : ℝ} {x : 𝓞 K} (hx : ¬ Prime (Ideal.span {x}))
    (hΛ : principalMangoldt x ≠ 0) (hX : (Ideal.absNorm (Ideal.span {x}):ℝ) ≤ X) :
    principalMangoldt x ≤ Real.log X ∧
    ∃ P : Ideal (𝓞 K), ∃ k : ℕ, (P.absNorm:ℝ) ≤ Real.sqrt X ∧
      (k:ℝ) ≤ Real.log X / Real.log 2 ∧ Ideal.span {x} = P^k := by
  obtain ⟨P,k,hP,hk,he,hl⟩ := proper_power hx hΛ
  rw [he,map_pow,Nat.cast_pow] at hX
  have h₂ : (2:ℝ) ≤ P.absNorm := by exact_mod_cast hP
  have h₁ : (1:ℝ) ≤ P.absNorm := by linarith
  have h₀ : (0:ℝ) < P.absNorm := zero_lt_one.trans_le h₁
  refine ⟨?_,P,k,Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ h₁ hk).trans hX),?_,he⟩
  · rw [hl]
    exact Real.log_le_log h₀ ((le_self_pow₀ h₁ (by omega : k ≠ 0)).trans hX)
  rw [le_div_iff₀ (Real.log_pos (by norm_num)),← Real.log_pow]
  exact Real.log_le_log (by positivity) ((pow_le_pow_left₀ (by norm_num) h₂ k).trans hX)

theorem proper_ideal_count {C X : ℝ} (hc : PrefixIdealBound K C) (hX : 1 ≤ X)
    (S : Finset (𝓞 K)) (hs : ∀ x ∈ S, ¬ Prime (Ideal.span {x}) ∧
      principalMangoldt x ≠ 0 ∧ (Ideal.absNorm (Ideal.span {x}):ℝ) ≤ X) :
    ((S.image (fun x => Ideal.span {x})).card : ℝ) ≤
      C * Real.sqrt X * (Real.log X / Real.log 2 + 1) := by
  choose P k hk using fun x : ↥S =>
    (proper_power_bounds (hs x x.property).1 (hs x x.property).2.1 (hs x x.property).2.2).2
  let A := Finset.univ.image P
  let B := Finset.range (⌊Real.log X / Real.log 2⌋₊ + 1)
  have hA : (A.card:ℝ) ≤ C * Real.sqrt X := by
    rw [← Fintype.card_coe]
    refine hc (fun x : ↥A => x.val) Subtype.val_injective _ (Real.one_le_sqrt.mpr hX) ?_
    rintro ⟨I,hI⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hI
    exact (hk x).1
  have hB : (B.card:ℝ) ≤ Real.log X / Real.log 2 + 1 := by
    have hl := Real.log_nonneg hX
    have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
    simp only [B,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hsub : S.image (fun x => Ideal.span {x}) ⊆
      (A ×ˢ B).image (fun z => z.1^z.2) := by
    intro I hI
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hI
    let y : ↥S := ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨(P y,k y),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem P (Finset.mem_univ y),
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (hk y).2.1))⟩,(hk y).2.2.symm⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans ?_
  rw [Finset.card_product,Nat.cast_mul]
  exact mul_le_mul hA hB (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hA)


/-- No injectivity of the generator map is required. A fixed bound
for the size of each fibre suffices. -/
theorem proper_power_cost {C X : ℝ} (hc : PrefixIdealBound K C) (hX : 1 ≤ X)
    (D : Finset (𝓞 K)) (hd : ∀ x ∈ D, (Ideal.absNorm (Ideal.span {x}):ℝ) ≤ X)
    (M : ℕ) (hf : ∀ x ∈ D, (D.filter (fun y => Ideal.span {y} = Ideal.span {x})).card ≤ M) :
    |(∑ x ∈ D, principalMangoldt x) -
      ∑ x ∈ D.filter (fun x => Prime (Ideal.span {x})),
        Real.log (Ideal.absNorm (Ideal.span {x}):ℝ)| ≤
      M * (C * Real.sqrt X * (Real.log X / Real.log 2 + 1)) * Real.log X := by
  let S := D.filter fun x => ¬ Prime (Ideal.span {x}) ∧ principalMangoldt x ≠ 0
  have hs (x) (hx : x ∈ S) :
      ¬ Prime (Ideal.span {x}) ∧ principalMangoldt x ≠ 0 ∧
      (Ideal.absNorm (Ideal.span {x}):ℝ) ≤ X := by
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hx
    exact ⟨h₂,h₃,hd _ h₁⟩
  have hcard : (S.card:ℝ) ≤ M * (C * Real.sqrt X * (Real.log X / Real.log 2 + 1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_ideal_count hc hX S hs)
      (Nat.cast_nonneg M))
    rw [← Nat.cast_mul,Nat.cast_le]
    refine Finset.card_le_mul_card_image _ _ ?_
    intro I hI
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hI
    refine (Finset.card_le_card ?_).trans (hf x (Finset.mem_filter.mp hx).1)
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,h⟩
  have he : (∑ x ∈ D, principalMangoldt x) -
      (∑ x ∈ D.filter (fun x => Prime (Ideal.span {x})),
        Real.log (Ideal.absNorm (Ideal.span {x}):ℝ)) =
      ∑ x ∈ S, principalMangoldt x := by
    unfold S
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : Prime (Ideal.span {x})
    · simp [h,principalMangoldt_prime h]
    by_cases h' : principalMangoldt x = 0 <;> simp [h,h']
  rw [he,abs_of_nonneg (Finset.sum_nonneg fun x _ => mangoldt_nonneg K x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hX))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  exact (proper_power_bounds (hs _ hx).1 (hs _ hx).2.1 (hs _ hx).2.2).1

end SarnakK.PrimeClasses
