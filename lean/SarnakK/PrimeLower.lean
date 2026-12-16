module

public import SarnakK.PrimeExpansion
public import SarnakK.ProfileWindow
public import SarnakK.MitsuiScale

/-!
# Prime windows from logarithmically weighted generator sums

The scaled support first gives a finite set of prime elements. The
triangle inequality converts mass to cardinality even for complex
weights. Compactness of the directions bounds the number of associates
uniformly in the scale, so we can then retain one generator per ideal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Set SarnakK.Frequency
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def primeWindow (W : C(V, ℂ)) (hW : HasCompactSupport W) (Q : ℝ) : Finset (𝓞 K) :=
  if h : 0 < Q then
    (prime_finite_support W hW h).toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  else ∅

theorem mem_primeWindow (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} {y : 𝓞 K} :
    y ∈ primeWindow W hW Q ↔
      0 < Q ∧ Prime (Ideal.span {y}) ∧ W (Q⁻¹ • arch K y) ≠ 0 := by
  by_cases hQ : 0 < Q
  · rw [primeWindow, dite_eq_left hQ, Finset.mem_map]
    constructor
    · rintro ⟨p,hp,e⟩
      change p.val = y at e
      subst y
      exact ⟨hQ,p.property,(prime_finite_support W hW hQ).mem_toFinset.mp hp⟩
    · rintro ⟨_,hp,hw⟩
      exact ⟨⟨y,hp⟩,(prime_finite_support W hW hQ).mem_toFinset.mpr hw,rfl⟩
  · simp [primeWindow,hQ]

theorem primeWindow_norm (W : C(V, ℂ)) (hW : HasCompactSupport W) {r R : ℝ}
    (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {Q : ℝ} {y : 𝓞 K} (hy : y ∈ primeWindow W hW Q) :
    (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈
      Icc (r * Q ^ Module.finrank ℚ K) (R * Q ^ Module.finrank ℚ K) := by
  obtain ⟨hQ,_,hw⟩ := (mem_primeWindow W hW).mp hy
  have h := hs _ hw
  rw [norm_arch_scale hQ] at h
  exact ⟨(le_div_iff₀ (pow_pos hQ _)).mp h.1, (div_le_iff₀ (pow_pos hQ _)).mp h.2⟩

theorem primeWindow_bound (W : C(V, ℂ)) (hW : HasCompactSupport W) {r R : ℝ}
    (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Q : ℝ}, 1 < Q → R ≤ Q →
      ‖∑' p : PrimeElement K,
        (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)‖ ≤
        (primeWindow W hW Q).card * (A * Real.log Q) := by
  let d := Module.finrank ℚ K
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport W) from hW).exists_bound_of_continuousOn
    W.continuous.continuousOn
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨((d : ℝ) + 1) * M, by positivity, ?_⟩
  intro Q hQ hR
  have hq := zero_lt_one.trans hQ
  let S := (prime_finite_support W hW hq).toFinset
  let f (p : PrimeElement K) :=
    (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)
  have he : (∑' p, f p) = ∑ p ∈ S, f p := by
    apply tsum_eq_sum
    intro p hp
    have hz : W (Q⁻¹ • arch K p.val) = 0 := by
      by_contra hn
      exact hp ((prime_finite_support W hW hq).mem_toFinset.mpr hn)
    unfold f
    rw [hz, mul_zero]
  have hf (p : PrimeElement K) (hp : p ∈ S) :
      ‖f p‖ ≤ ((d : ℝ) + 1) * M * Real.log Q := by
    have hw : W (Q⁻¹ • arch K p.val) ≠ 0 :=
      (prime_finite_support W hW hq).mem_toFinset.mp hp
    have hm : ‖W (Q⁻¹ • arch K p.val)‖ ≤ M :=
      (hB _ (subset_tsupport W hw)).trans (le_max_right _ _)
    let N := (Ideal.absNorm (primePlace p).asIdeal : ℝ)
    have hN : 1 ≤ N := by
      have hn : 1 ≤ Ideal.absNorm (primePlace p).asIdeal :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.property.ne_zero)
      unfold N
      exact_mod_cast hn
    have hN' : N ≤ Q * Q ^ d := by
      have hu := (hs _ hw).2
      rw [norm_arch_scale hq] at hu
      exact (div_le_iff₀ (pow_pos hq _)).mp (hu.trans hR)
    have hl : Real.log N ≤ ((d : ℝ) + 1) * Real.log Q := by
      refine (Real.log_le_log (zero_lt_one.trans_le hN) hN').trans_eq ?_
      rw [Real.log_mul hq.ne' (pow_pos hq _).ne', Real.log_pow]
      ring
    change ‖(Real.log N : ℂ) * W (Q⁻¹ • arch K p.val)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN)]
    exact (mul_le_mul hl hm (norm_nonneg _) (mul_nonneg (by positivity)
      (Real.log_pos hQ).le)).trans_eq (by ring)
  change ‖∑' p, f p‖ ≤ _
  rw [he, primeWindow, dite_eq_left hq, Finset.card_map]
  exact (norm_sum_le S f).trans ((Finset.sum_le_sum hf).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]))

variable {α : Type} {l : Filter α} {P : α → ℕ}

theorem weighted_mitsui (W : C(V, ℂ)) (hW : HasCompactSupport W) {r R : ℝ}
    (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (hP : Tendsto P l atTop) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ᶠ n in l, c * (P n : ℝ) ^ Module.finrank ℚ K ≤
      ‖∑' p : PrimeElement K, (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
        W ((P n : ℝ)⁻¹ • arch K p.val)‖) :
    MitsuiLower (fun n => primeWindow W hW (P n : ℝ)) P l := by
  obtain ⟨A,hA,ha⟩ := primeWindow_bound W hW hs
  have ht : Tendsto (fun n => (P n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hP
  refine ⟨c / A, div_pos hc hA, ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop R), hmass] with n hq hR hn
  rw [div_le_iff₀ (Real.log_pos hq), div_mul_eq_mul_div, div_le_iff₀ hA]
  exact (hn.trans (ha hq hR)).trans_eq (by ring)

/-- A fixed finite set of units contains every ratio of two associates
in any one of the scaled supports. -/
theorem primeWindow_units (W : C(V, ℂ)) (hW : HasCompactSupport W) {r : ℝ}
    (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ Q : ℝ, ∀ x ∈ primeWindow W hW Q,
      ∀ u : (𝓞 K)ˣ, x * u.val ∈ primeWindow W hW Q → u ∈ E := by
  have hc := compact_direction_support W hW hr hs
  have hf := normUnits_finite (hc.inv.mul hc)
  refine ⟨hf.toFinset, ?_⟩
  intro Q x hx u hu
  have hd (y : 𝓞 K) (hy : y ∈ primeWindow W hW Q) :
      direction (arch K y) ∈ direction '' tsupport W := by
    obtain ⟨hQ,_,hw⟩ := (mem_primeWindow W hW).mp hy
    exact ⟨_,subset_tsupport W hw,direction_smul (inv_pos.mpr hQ) _⟩
  let p : PrimeElement K := ⟨x, ((mem_primeWindow W hW).mp hx).2.1⟩
  have hm : direction (arch K p.val) * normUnits K u ∈ direction '' tsupport W := by
    rw [← direction_translate p u]
    exact hd _ hu
  have he := Set.mul_mem_mul (Set.inv_mem_inv.mpr (hd p.val hx)) hm
  rw [inv_mul_cancel_left] at he
  exact hf.mem_toFinset.mpr he

theorem primeWindow_representatives (W : C(V, ℂ)) (hW : HasCompactSupport W) {r : ℝ}
    (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q : ℝ, ∃ T : Finset (𝓞 K), T ⊆ primeWindow W hW Q ∧
      Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑T ∧
      (primeWindow W hW Q).card ≤ T.card * m := by
  obtain ⟨E,hE⟩ := primeWindow_units W hW hr hs
  refine ⟨E.card + 1, Nat.succ_pos _, ?_⟩
  intro Q
  let S := primeWindow W hW Q
  let f (y : 𝓞 K) := Ideal.span ({y} : Set (𝓞 K))
  have hf : Set.SurjOn f (↑S) ↑(S.image f) := by
    intro y hy
    exact Finset.mem_image.mp hy
  obtain ⟨T,hT,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := f) ↑S (S.image f) hf
  refine ⟨T,fun _ h => hT h,hi,?_⟩
  let g (v : 𝓞 K × (𝓞 K)ˣ) := v.1 * v.2.val
  have hcover : S ⊆ (T ×ˢ E).image g := by
    intro y hy
    have hmem : f y ∈ T.image f := by
      rw [he]
      exact Finset.mem_image_of_mem f hy
    obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hmem
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hxy
    have hxu : x * u.val ∈ primeWindow W hW Q := by
      rw [hu]
      exact hy
    exact Finset.mem_image.mpr ⟨(x,u),Finset.mem_product.mpr ⟨hx,hE Q x (hT hx) u hxu⟩,hu⟩
  exact ((Finset.card_le_card hcover).trans Finset.card_image_le).trans
    ((Finset.card_product T E).le.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- Pass to generators of pairwise different prime ideals while preserving
the Mitsui lower bound and both norm inequalities. -/
theorem distinct_mitsui (W : C(V, ℂ)) (hW : HasCompactSupport W) {r R : ℝ}
    (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (hP : Tendsto P l atTop) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ᶠ n in l, c * (P n : ℝ) ^ Module.finrank ℚ K ≤
      ‖∑' p : PrimeElement K, (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
        W ((P n : ℝ)⁻¹ • arch K p.val)‖) :
    ∃ T : α → Finset (𝓞 K), MitsuiLower T P l ∧
      (∀ n, T n ⊆ primeWindow W hW (P n : ℝ)) ∧
      (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
      ∀ n, ∀ y ∈ T n, Prime (Ideal.span {y}) ∧
        (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈ Icc (r * (P n : ℝ) ^ Module.finrank ℚ K)
          (R * (P n : ℝ) ^ Module.finrank ℚ K) := by
  obtain ⟨m,hm,h⟩ := primeWindow_representatives W hW hr (fun z hz => (hs z hz).1)
  choose T hT hi hcard using fun n => h (P n : ℝ)
  refine ⟨T, ?_, hT, hi, fun n y hy => ⟨((mem_primeWindow W hW).mp (hT n hy)).2.1,
    primeWindow_norm W hW hs (hT n hy)⟩⟩
  obtain ⟨a,ha,hl⟩ := weighted_mitsui W hW hs hP hc hmass
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨a / m, div_pos ha hm', ?_⟩
  filter_upwards [hl] with n hn
  rw [div_mul_eq_mul_div, div_right_comm, div_le_iff₀ hm']
  refine hn.trans ?_
  exact_mod_cast hcard n

end SarnakK.Hecke
