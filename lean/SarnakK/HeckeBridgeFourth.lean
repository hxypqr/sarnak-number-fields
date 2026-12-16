module

public import SarnakK.HeckeBridgePairs
public import SarnakK.AnnulusMoment

/-!
# The fourth-moment estimate for two independent prime marks

The product of the two pair ideals has norm at most the fourth power
of the norm bound. A translated box of at least this side has density
at most a fixed multiple of the reciprocal norm. Repetitions within
either family are allowed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem band_box_density (e : Coordinates K) (z : 𝓞 K) (N : ℕ)
    (I : Ideal (𝓞 K)) (hI : 0 < (Ideal.absNorm I : ℝ))
    (hn : (Ideal.absNorm I : ℝ) ≤ N) :
    (∑ n ∈ (cube e N).image (fun i => z+i), if n ∈ I then (1 : ℝ) else 0) ≤
      (2 * (N : ℝ))^dK * (Ideal.absNorm I : ℝ)⁻¹ := by
  have hp : I ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (Nat.cast_pos.mp hI).ne'
  have hh := (box_residue_count e I hp z N).2
  rw [Finset.sum_boole,← div_eq_mul_inv,le_div_iff₀ hI,mul_comm]
  have hcast := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at hcast
  exact hcast.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _)

theorem four_hit_bound (e : Coordinates K) (z : 𝓞 K) (N : ℕ)
    {p q r s : 𝓞 K} (h₁ : p ≠ q → IsCoprime (Ideal.span {p}) (Ideal.span {q}))
    (h₂ : r ≠ s → IsCoprime (Ideal.span {r}) (Ideal.span {s}))
    (hd : IsCoprime (bandPair p q) (bandPair r s))
    (hp : 0 < (Ideal.absNorm (bandPair p q) : ℝ))
    (hr : 0 < (Ideal.absNorm (bandPair r s) : ℝ))
    (hn : (Ideal.absNorm (bandPair p q) : ℝ) * Ideal.absNorm (bandPair r s) ≤ N) :
    (∑ n ∈ (cube e N).image (fun i => z+i),
      (markHit p n * markHit q n) * (markHit r n * markHit s n)) ≤
      ((2 * (N : ℝ))^dK * (Ideal.absNorm (bandPair p q) : ℝ)⁻¹) *
        (Ideal.absNorm (bandPair r s) : ℝ)⁻¹ := by
  let I := bandPair p q * bandPair r s
  have he : (Ideal.absNorm I : ℝ) =
      (Ideal.absNorm (bandPair p q) : ℝ) * Ideal.absNorm (bandPair r s) := by
    unfold I
    rw [map_mul,Nat.cast_mul]
  have hb := band_box_density e z N I (he.symm ▸ mul_pos hp hr) (he.le.trans hn)
  rw [he,mul_inv_rev,mul_comm (Ideal.absNorm (bandPair r s) : ℝ)⁻¹,← mul_assoc] at hb
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hb
  intro n _
  rw [bandPair_hit h₁,bandPair_hit h₂]
  have hiff : n ∈ I ↔ n ∈ bandPair p q ∧ n ∈ bandPair r s := by
    unfold I
    rw [Ideal.mul_eq_inf_of_isCoprime hd]
    rfl
  by_cases h : n ∈ bandPair p q <;> by_cases h' : n ∈ bandPair r s <;> simp [hiff,h,h']

variable {P Q : Finset (𝓞 K)}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hip : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hiq : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {M : ℝ} (hm : 1 ≤ M)
    (hP : ∀ p ∈ P, ‖normN p‖ ≤ M) (hQ : ∀ q ∈ Q, ‖normN q‖ ≤ M)

set_option maxHeartbeats 1300000 in
include hp hq hip hiq hd hm hP hQ in
theorem two_band_box (e : Coordinates K) (z : 𝓞 K) (N : ℕ) (hn : M^4 ≤ N)
    (hmp : 0 < realMass P) (hmq : 0 < realMass Q) :
    (∑ n ∈ (cube e N).image (fun i => z+i),
      ‖orderedMass Q 1 n‖^2 * ‖orderedMass P 1 n‖^2) ≤
      ((2 * (N : ℝ))^dK * (1 + (realMass Q)⁻¹)) * (1 + (realMass P)⁻¹) := by
  have hcop (p : 𝓞 K) (h : p ∈ P) (q : 𝓞 K) (h' : q ∈ Q) :
      IsCoprime (Ideal.span {p}) (Ideal.span {q}) :=
    prime_ideal_coprime (Ideal.isPrime_of_prime (hp p h)) (hp p h).ne_zero
      (Ideal.isPrime_of_prime (hq q h')) (hq q h').ne_zero (hd p h q h').symm
  refine band_square_bound _ P (fun n => ‖orderedMass Q 1 n‖^2) hmp (by positivity) ?_
  intro p h₁ q h₂
  obtain ⟨hpos,hb⟩ := bandPair_bounds (hp p h₁) (hp q h₂) hm (hP p h₁) (hP q h₂)
  rw [mul_right_comm]
  have hh := band_square_bound ((cube e N).image (fun i => z+i)) Q
    (fun n => markHit p n * markHit q n) hmq
    (by positivity : 0 ≤ (2 * (N : ℝ))^dK * (Ideal.absNorm (bandPair p q) : ℝ)⁻¹)
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun n _ => mul_comm _ _))) (hh ?_)
  intro r h₃ s h₄
  obtain ⟨hpos',hb'⟩ := bandPair_bounds (hq r h₃) (hq s h₄) hm (hQ r h₃) (hQ s h₄)
  refine four_hit_bound e z N (fun h => prime_ideal_coprime
    (Ideal.isPrime_of_prime (hp p h₁)) (hp p h₁).ne_zero
    (Ideal.isPrime_of_prime (hp q h₂)) (hp q h₂).ne_zero (fun he => h (hip h₁ h₂ he)))
    (fun h => prime_ideal_coprime
      (Ideal.isPrime_of_prime (hq r h₃)) (hq r h₃).ne_zero
      (Ideal.isPrime_of_prime (hq s h₄)) (hq s h₄).ne_zero (fun he => h (hiq h₃ h₄ he)))
    (bandPair_coprime (hcop p h₁ r h₃) (hcop p h₁ s h₄)
      (hcop q h₂ r h₃) (hcop q h₂ s h₄)) hpos hpos' ?_
  exact (mul_le_mul hb hb' hpos'.le (sq_nonneg _)).trans
    ((show M^2 * M^2 = M^4 by ring).le.trans hn)

theorem two_band_annulus (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M : ℝ}, 1 ≤ M → M^4 ≤ X →
    ∀ P Q : Finset (𝓞 K),
    (∀ p ∈ P, Prime (Ideal.span {p})) → (∀ q ∈ Q, Prime (Ideal.span {q})) →
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑Q →
    (∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) →
    (∀ p ∈ P, ‖normN p‖ ≤ M) → (∀ q ∈ Q, ‖normN q‖ ≤ M) →
    1 ≤ realMass P → 1 ≤ realMass Q →
    harmonicMoment (annulus K L X) (level P (orderedMass Q 1) 1) ≤ B := by
  obtain ⟨R,hR,hbox⟩ := outer_mark_box e hL
  have hl := zero_lt_one.trans hL
  refine ⟨(2 * R * L)^dK * 4,by positivity,?_⟩
  filter_upwards [hbox,eventually_gt_atTop (0 : ℝ)] with X hb hX
  intro M hm hn P Q hp hq hip hiq hd hP hQ hmp hmq
  obtain ⟨z,N,hlo,hhi,hs⟩ := hb
  have hmp' := zero_lt_one.trans_le hmp
  have hmq' := zero_lt_one.trans_le hmq
  have h := two_band_box hp hq hip hiq hd hm hP hQ e z N (hn.trans hlo) hmp' hmq'
  refine (harmonicMoment_box e hl hX hs _).trans ?_
  have hv : ((2 * N : ℝ)^dK * (1 + (realMass Q)⁻¹)) * (1 + (realMass P)⁻¹) ≤
      (2 * N : ℝ)^dK * 4 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul (by linarith [inv_le_one_of_one_le₀ hmq] : 1 + (realMass Q)⁻¹ ≤ 2)
      (by linarith [inv_le_one_of_one_le₀ hmp] : 1 + (realMass P)⁻¹ ≤ 2)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum ?_).trans (h.trans hv))
    (by positivity : 0 ≤ (X/L)^dK)).trans ?_
  · intro n _
    rw [level,norm_mul,mul_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)) 2) (sq_nonneg _)
  · rw [← div_mul_eq_mul_div,← div_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
    rw [div_le_iff₀ (by positivity : 0 < X/L)]
    exact (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp <;> ring)

end SarnakK.PrimeTransfer
