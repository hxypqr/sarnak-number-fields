module

public import SarnakK.HeckeRegular

/-!
# Counting nearby zeros by the real part at two

The finite multiset includes multiplicities. The estimates on the real
part sum and on the remainder of the partial fraction formula are inputs.
The number of nearby zeros and their contribution to the shifted line
are deduced here.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex

def atTwo (y : ℝ) (ρ : ℂ) : ℝ := (((⟨2,y⟩ : ℂ) - ρ)⁻¹).re

theorem nearby_contribution {ρ : ℂ} {y : ℝ}
    (h₀ : 0 ≤ ρ.re) (h₁ : ρ.re ≤ 1) (hi : |y - ρ.im| ≤ 1) :
    1 / 5 ≤ atTwo y ρ := by
  have hn : (⟨2,y⟩ : ℂ) - ρ ≠ 0 := by
    intro h
    have he : (2 : ℝ) = ρ.re := congrArg Complex.re (sub_eq_zero.mp h)
    linarith
  unfold atTwo
  rw [inv_re, le_div_iff₀ (normSq_pos.mpr hn), normSq_apply, sub_re, sub_im]
  change 1 / 5 * ((2 - ρ.re) * (2 - ρ.re) + (y - ρ.im) * (y - ρ.im)) ≤ 2 - ρ.re
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]

theorem nearby_count (Z : Multiset ℂ) {y : ℝ}
    (hz : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |y - ρ.im| ≤ 1) :
    (Z.card : ℝ) ≤ 5 * (Z.map (atTwo y)).sum := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons ρ Z ih =>
    obtain ⟨h₀,h₁,hi⟩ := hz ρ (Multiset.mem_cons.mpr (.inl rfl))
    have h := ih (fun z h => hz z (Multiset.mem_cons.mpr (.inr h)))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h, nearby_contribution h₀ h₁ hi]

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.from_partial_fractions (D : Regularized χ) {s : ℂ}
    (hs : 7 / 8 + 1 / 100 ≤ s.re) (Z : Multiset ℂ)
    (hz : ∀ ρ ∈ Z, D.F ρ = 0 ∧ 0 ≤ ρ.re ∧ |s.im - ρ.im| ≤ 1)
    {U V : ℝ} (h₂ : (Z.map (atTwo s.im)).sum ≤ U)
    (hr : ‖logDeriv D.F s - (Z.map (fun ρ => (s - ρ)⁻¹)).sum‖ ≤ V) :
    ‖logDeriv D.F s‖ ≤ V + 500 * U := by
  have hcount := nearby_count Z (y := s.im) (by
    intro ρ hρ
    obtain ⟨h,h₀,hi⟩ := hz ρ hρ
    have h₁ : ρ.re ≤ 7 / 8 := le_of_not_gt (fun hp => D.free _ hp h)
    exact ⟨h₀,by linarith,hi⟩)
  have hsum := D.zero_sum hs Z (fun ρ h => (hz ρ h).1)
  let v := (Z.map (fun ρ => (s - ρ)⁻¹)).sum
  have ht := norm_add_le (logDeriv D.F s - v) v
  rw [sub_add_cancel] at ht
  unfold v at ht
  refine ht.trans ?_
  linarith only [hr,hsum,hcount,h₂]

theorem conductor_weight {B T : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (y : ℝ) :
    1 + Real.log (B * (T + |y|)) ^ 2 ≤
      (3 + 2 * Real.log (B * T) ^ 2) * (1 + y ^ 2) := by
  have hb : 0 < B := by linarith
  have ht : 0 < T := by linarith
  have hp : 0 ≤ Real.log (B * (T + |y|)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB
      (hT.trans (le_add_of_nonneg_right (abs_nonneg y))))
  have he : B * (T + |y|) = B * T * (1 + |y| / T) := by
    field_simp <;> ring
  have hu : Real.log (B * (T + |y|)) ≤ Real.log (B * T) + |y| := by
    rw [he, Real.log_mul (by positivity) (by positivity)]
    refine add_le_add le_rfl ?_
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + |y| / T by positivity)
    rw [add_sub_cancel_left] at h
    exact h.trans (div_le_self (abs_nonneg y) hT)
  have hsq := pow_le_pow_left₀ hp hu 2
  have haux := sq_nonneg (Real.log (B * T) - |y|)
  rw [add_sq, sq_abs] at hsq
  rw [sub_sq, sq_abs] at haux
  nlinarith [mul_nonneg (sq_nonneg (Real.log (B * T))) (sq_nonneg y)]

end SarnakK.Hecke
