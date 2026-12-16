module

public import SarnakK.HeckeBridgeFourth
public import SarnakK.HeckeBridgeGram

/-!
# Diagonal control for the four-family Gram estimate

The variance is normalized by one power of the reciprocal mass.
The permitted window is an annulus at either of the two lower lengths.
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

theorem band_box_second (e : Coordinates K) (z : 𝓞 K) (N : ℕ)
    {P : Finset (𝓞 K)} (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    {M : ℝ} (hm : 1 ≤ M) (hP : ∀ p ∈ P, ‖normN p‖ ≤ M)
    (hn : M^2 ≤ N) (hmp : 0 < realMass P) :
    (∑ n ∈ (cube e N).image (fun i => z+i), ‖orderedMass P 1 n‖^2) ≤
      (2 * (N : ℝ))^dK * (1 + (realMass P)⁻¹) := by
  have h := band_square_bound ((cube e N).image (fun i => z+i)) P (fun _ => 1)
    hmp (by positivity : 0 ≤ (2 * (N : ℝ))^dK)
  simp only [one_mul] at h
  apply h
  intro p h₁ q h₂
  obtain ⟨ha,hb⟩ := bandPair_bounds (hp p h₁) (hp q h₂) hm (hP p h₁) (hP q h₂)
  have hcop (h : p ≠ q) := prime_ideal_coprime
    (Ideal.isPrime_of_prime (hp p h₁)) (hp p h₁).ne_zero
    (Ideal.isPrime_of_prime (hp q h₂)) (hp q h₂).ne_zero (fun he => h (hi h₁ h₂ he))
  simp only [bandPair_hit hcop]
  exact band_box_density e z N (bandPair p q) ha (hb.trans hn)

set_option maxHeartbeats 1000000 in
theorem band_variance (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {M : ℝ}, 1 ≤ M → M^2 ≤ X →
    ∀ P : Finset (𝓞 K), (∀ p ∈ P, Prime (Ideal.span {p})) →
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
    (∀ p ∈ P, ‖normN p‖ ≤ M) → 0 < realMass P → realMass P ≤ 1 →
    ∀ A : 𝓞 K → ℂ, (∀ x, ‖A x‖ ≤ 1) →
    realMass P * harmonicMoment (annulus K L X) (bandVector P A) ≤ C := by
  obtain ⟨R,hR,hbox⟩ := outer_mark_box e hL
  have hl := zero_lt_one.trans hL
  refine ⟨6 * (2 * R * L)^dK,by positivity,?_⟩
  filter_upwards [hbox,eventually_gt_atTop (0 : ℝ)] with X hb hX
  intro M hm hn P hp hi hP hmp hmp' A hA
  obtain ⟨z,N,hlo,hhi,hs⟩ := hb
  let B := (cube e N).image (fun i => z+i)
  let T := (2 * (N : ℝ))^dK
  have hT : 0 ≤ T := by unfold T; positivity
  have hcard : (B.card : ℝ) ≤ T := by
    unfold B T
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : 𝓞 K => z+i) from
      fun _ _ h => add_left_cancel h),card_cube,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N]) _
  have hsq : (∑ n ∈ B, ‖bandVector P A n‖^2) ≤
      2 * (T * (1 + (realMass P)⁻¹) + T) := by
    calc
      _ ≤ ∑ n ∈ B, 2 * (‖orderedMass P 1 n‖^2 + 1) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [bandVector,norm_mul]
        have h₁ := mul_le_of_le_one_right (norm_nonneg (orderedMass P 1 n - 1)) (hA n)
        have h₂ := norm_sub_le (orderedMass P 1 n) 1
        rw [norm_one] at h₂
        refine (pow_le_pow_left₀ (by positivity) (h₁.trans h₂) 2).trans ?_
        nlinarith only [sq_nonneg (‖orderedMass P 1 n‖ - 1)]
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (band_box_second e z N hp hi hm hP (hn.trans hlo) hmp) hcard) (by norm_num)
  have hmul : realMass P * (∑ n ∈ B, ‖bandVector P A n‖^2) ≤ 6 * T := by
    refine (mul_le_mul_of_nonneg_left hsq hmp.le).trans ?_
    calc
      _ = 4 * (realMass P * T) + 2 * T := by field_simp <;> ring
      _ ≤ _ := by linarith only [mul_le_of_le_one_left hT hmp']
  refine (mul_le_mul_of_nonneg_left (harmonicMoment_box e hl hX hs _) hmp.le).trans ?_
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (X/L)^dK)).trans ?_
  unfold T
  rw [mul_div_assoc,← div_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
  rw [div_le_iff₀ (by positivity : 0 < X/L)]
  exact (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp <;> ring)

end SarnakK.PrimeTransfer
