module

public import SarnakK.RealizeKThreeScales

/-!
# Quantitative symmetry at the chosen scales
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Cost
open scoped Classical

variable {z s : ℕ}

theorem rows_good (hz : 0 < z) : (rows z:ℝ)⁻¹ < ((signal z:ℝ)⁻¹)^4 / 2 := by
  have := signal_pos hz
  rw [rows,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,inv_pow]
  field_simp
  norm_num

theorem steps_good (hz : 0 < z) :
    8 ≤ ((signal z:ℝ)⁻¹)^4 * (steps z * (tolerance z:ℝ)⁻¹) := by
  have := signal_pos hz
  have := tolerance_pos hz
  rw [steps,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,inv_pow]
  field_simp
  norm_num

theorem radius_good (hz : 0 < z) :
    rows z * (steps z * (radius z:ℝ)⁻¹) ≤ 1/16 := by
  have := radius_pos hz
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h : rows z * steps z * 16 ≤ radius z :=
    (show rows z * steps z * 16 = 16 * rows z * steps z by ring).le.trans
      (Nat.le_add_right _ _)
  exact_mod_cast h

theorem radius_le (hz : 0 < z) : (radius z:ℝ)⁻¹ ≤ 1/4 := by
  have h := rows_pos hz
  have h' := steps_pos hz
  have he : 4 ≤ radius z :=
    (show 4 ≤ 16*rows z*steps z by nlinarith).trans (Nat.le_add_right _ _)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)

theorem wave_bound (hs : s ≤ rank z) : (wavePrice s)⁻¹ ≤ wave z := by
  have he (x : ℝ) : (x⁻¹ * (x⁻¹ * (1/4))^2)⁻¹ = 16*x^3 := by
    rw [mul_inv,inv_inv,← inv_pow,mul_inv,inv_inv]
    ring
  rw [wavePrice,waveSize,show (1:ℝ)/32/100 = 3200⁻¹ by norm_num,inv_pow,he,← pow_mul]
  have ha : 16*3200^(2*s*3) ≤ wave z :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 2*s*3 ≤ 6*rank z))
  exact_mod_cast ha

theorem wave_good (hz : 0 < z) (hs : s ≤ rank z) :
    8*(radius z:ℝ)⁻¹ / wavePrice s + (radius z:ℝ)⁻¹ ≤ (tolerance z:ℝ)⁻¹/2 := by
  have := tolerance_pos hz
  have := radius_pos hz
  rw [div_eq_mul_inv,mul_right_comm,← add_one_mul,← div_eq_mul_inv,
    show (tolerance z:ℝ)⁻¹/2 = 1/(2*tolerance z:ℝ) by ring,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (wave_bound hs) (by norm_num : (0:ℝ) ≤ 8)) 1)
    (by positivity)) ?_
  rw [show (8*(wave z:ℝ)+1)*(2*tolerance z) = 2*(8*wave z+1)*tolerance z by ring]
  exact_mod_cast (show 2*(8*wave z+1)*tolerance z ≤ radius z from Nat.le_add_left _ _)

theorem tolerance_good {r : ℕ} (hz : 0 < z) (hr : r ≤ rank z) :
    (r:ℝ)^2 * (tolerance z:ℝ)⁻¹ ≤ (signal z:ℝ)⁻¹ / 4 := by
  have := signal_pos hz
  have := rank_pos z
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hr) 2) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [tolerance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp
  norm_num

end SarnakK.Hecke.CoordinateInverse.Derivative.Cost
