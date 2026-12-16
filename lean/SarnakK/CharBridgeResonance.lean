module

public import SarnakK.CharBridgeOscillation
public import SarnakK.CharBridgeShifted

/-! # Exceptional angular modes must pay the ambient oscillation cost -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem resonant_mode {σ τ : ↥(normOne K) →ₜ* Circle} {ν : AngMode K}
    (hφ : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily (σ * τ) ν x = 1)
    (y : ↥(normOne K)) :
    σ y = (τ⁻¹) y / liftMode ν y := by
  have h := hφ y.val.val (unitNorm_pos y.val).ne'
  rw [angularFamily,angularLift,direction_normOne] at h
  have he : (σ y * τ y) * liftMode ν y = 1 := Subtype.ext h
  apply mul_right_cancel (b := τ y * liftMode ν y)
  rw [← mul_assoc,he]
  change 1 = (τ y)⁻¹ / liftMode ν y * (τ y * liftMode ν y)
  rw [mul_comm (τ y),← mul_assoc,div_mul_cancel,inv_mul_cancel]

private theorem resonance_size {L P d n t : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) (hn : 1 ≤ n)
    (hP : 4096*(1+L+d)*(1+t^2)*n < P) :
    16 < P ∧ 2592*n < P ∧ 512*L < P ∧ 256*d*|t| < P := by
  have ht : 1 ≤ 1 + t^2 := by nlinarith
  have ht' : |t| ≤ 1 + t^2 := by nlinarith [sq_abs t,sq_nonneg (|t| - 1)]
  have h₁ := le_mul_of_one_le_right
    (by positivity : (0:ℝ) ≤ 4096*(1+L+d)*(1+t^2)) hn
  have h₂ := le_mul_of_one_le_right
    (by positivity : (0:ℝ) ≤ 4096*(1+L+d)) ht
  have h₃ := le_mul_of_one_le_left (by linarith : 0 ≤ n)
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1+L+d) ht)
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  have he := mul_le_mul (by linarith : 256*d ≤ 4096*(1+L+d)) ht'
    (abs_nonneg _) (by positivity)
  linarith

def resonanceCost (K : Type) [Field K] [NumberField K] (L : ℝ) :=
  4096 * (1 + L + (Module.finrank ℚ K:ℝ))

set_option maxHeartbeats 1000000 in
theorem high_mode_size {σ τ : ↥(normOne K) →ₜ* Circle} {t L P : ℝ}
    (hP : 0 < P) (hL : 0 ≤ L)
    (hτ : ∀ y, ‖((τ⁻¹) y:ℂ)-1‖ ≤ L*‖y.val.val-1‖)
    (hhigh : ¬ NearChar (polarChar σ t) (8/P) (1/4)) (ν : AngMode K)
    (hφ : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily (σ * τ) ν x = 1) :
    P ≤ resonanceCost K L * (1+t^2) * (1+(angHeight ν:ℝ)) := by
  by_contra! he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := resonance_size hL (Nat.cast_nonneg dK)
    (le_add_of_nonneg_right (Nat.cast_nonneg (angHeight ν))) he
  apply hhigh
  intro x hx
  have hx' := (lt_div_iff₀ hP).mp hx
  have hy : ‖x.val-1‖ ≤ 1/2 := hx.le.trans ((div_le_iff₀ hP).mpr (by linarith))
  let y := direction x.val
  have hy' : ‖y.val.val-1‖ ≤ 4*(8/P) := (direction_distance hy).trans (by linarith)
  have hτ' : ‖((τ⁻¹) y:ℂ)-1‖ ≤ 1/16 := by
    refine (hτ y).trans ((mul_le_mul_of_nonneg_left hy' hL).trans ?_)
    field_simp
    linarith
  have hn : (3:ℝ)^4*‖y.val.val-1‖ < 1/(1 + (angHeight ν:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hy' (by positivity : (0:ℝ) ≤ 3^4)).trans_lt ?_
    field_simp
    linarith
  have hν : ‖(liftMode ν y:ℂ)-1‖ ≤ 1/8 := by linarith [mode_oscillation ν 4 y hn]
  have hσ : ‖(σ y:ℂ)-1‖ ≤ 3/16 := by
    rw [resonant_mode hφ y]
    exact (circle_distance_bound _ _).trans (by linarith)
  have hr : ‖(Circle.exp (Real.log (mixedEmbedding.norm x.val) * t) : ℂ)-1‖ ≤ 1/16 := by
    rw [Circle.coe_exp,mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:= Real.log (mixedEmbedding.norm x.val) * t)).trans ?_
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right ((normLog_distance hy).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.le (by norm_num))
        (Nat.cast_nonneg _))) (abs_nonneg _)).trans ?_
    field_simp
    linarith
  exact (circle_mul_distance (σ y)
    (Circle.exp (Real.log (mixedEmbedding.norm x.val) * t))).trans (by linarith)

end SarnakK.Hecke