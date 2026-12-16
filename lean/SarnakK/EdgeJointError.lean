module

public import SarnakK.EdgeJointWindow

/-!
# Power saving after dividing by the actual graph volume
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open MarkGraph Filter SimLift

theorem primeError_inv {Q : ℕ} {z : ℝ} (hz : 0 < z) (h : z^20 ≤ (Q:ℝ)) :
    primeError Q ≤ z⁻¹ := by
  have hQ : 0 < (Q:ℝ) := lt_of_lt_of_le (by positivity) h
  have hp : z ≤ (Q:ℝ)^((1:ℝ)/20) := by
    have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1:ℝ)/20)
    rw [← Real.rpow_natCast_mul hz.le,show (↑(20:ℕ):ℝ)*(1/20) = 1 by norm_num,
      Real.rpow_one] at hh
    exact hh
  unfold primeError
  rw [neg_div,Real.rpow_neg hQ.le]
  exact (inv_le_inv₀ (hz.trans_le hp) hz).mpr hp

theorem joint_error {α γ Y : ℝ} {Q : ℕ} (hα : 0 < α) (hy : 0 < Y) :
    2*((1/(α*Y))*(2*(2*primeError Q)^2)*(γ*Y)) =
      16*γ/α*(primeError Q)^2 := by
  field_simp
  ring

theorem joint_error_small {α γ Y t z : ℝ} {Q : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hy : 0 < Y)
    (hz : 0 < z) (hg : 64*γ/α ≤ z)
    (hq : z^20 ≤ (Q:ℝ)) (ht : 1 ≤ t*z) :
    2*((1/(α*Y))*(2*(2*primeError Q)^2)*(γ*Y)) ≤ t/4 := by
  rw [joint_error hα hy]
  calc
    _ ≤ 16*γ/α*(z⁻¹)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold primeError; positivity) (primeError_inv hz hq) 2) (by positivity)
    _ ≤ z/4*(z⁻¹)^2 := mul_le_mul_of_nonneg_right (by rw [show 16*γ/α = 64*γ/α/4 by ring]; gcongr) (by positivity)
    _ = (1/z)/4 := by field_simp
    _ ≤ t/4 := div_le_div_of_nonneg_right ((div_le_iff₀ hz).mpr ht) (by norm_num)

theorem joint_window_small {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (a b B J : ℕ)
    (hb : 32 ≤ b) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
    ∀ {Y t : ℝ}, 0 < Y → 1 ≤ t * Real.log X →
      2*((1/(α*Y))*(2*(2*primeError (2^u))^2)*(γ*Y)) ≤ t/4 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64*γ/α)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hx hX
  intro i u H w Y t hy ht
  apply joint_error_small hα hγ hy (zero_lt_one.trans_le hX) hx _ ht
  exact_mod_cast (pow_le_pow_right₀ hX (by omega : 20 ≤ b)).trans w.large_lower

end SarnakK.PrimeTransfer.ArchPeriod
