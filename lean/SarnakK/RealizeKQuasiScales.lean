module

public import SarnakK.RealizeKQuasiCost

/-!
# Radius and correlation inequalities in the logarithmic parameter
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
open scoped Classical

variable {z s r D : ℕ}

theorem signal_inv (z : ℕ) :
    ((2:ℝ)^z)⁻¹ * ((2:ℝ)^z)⁻¹ = (signal z:ℝ)⁻¹ := by
  rw [signal,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_two,mul_inv]

theorem rows_good (z : ℕ) : ((2:ℝ)^rows z)⁻¹ < ((signal z:ℝ)⁻¹)^4 / 2 := by
  have h : (2:ℝ)^rows z = 4*(signal z:ℝ)^4 := by
    rw [rows,signal,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm 8 z,pow_mul]
    ring
  have := signal_pos z
  rw [h,inv_pow]
  field_simp
  norm_num

theorem steps_good :
    8 ≤ ((signal z:ℝ)⁻¹)^4 * (steps z * (tolerance z:ℝ)⁻¹) := by
  have := signal_pos z
  have := tolerance_pos z
  rw [steps,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,inv_pow]
  field_simp
  norm_num

theorem radius_good :
    rows z * (steps z * (radius z:ℝ)⁻¹) ≤ 1/16 := by
  have := radius_pos z
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h : rows z * steps z * 16 ≤ radius z :=
    (show rows z * steps z * 16 = 16 * rows z * steps z by ring).le.trans
      (Nat.le_add_right _ _)
  exact_mod_cast h

theorem radius_le : (radius z:ℝ)⁻¹ ≤ 1/4 := by
  have h := rows_pos z
  have h' := steps_pos z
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

theorem wave_good (hs : s ≤ rank z) :
    8*(radius z:ℝ)⁻¹ / wavePrice s + (radius z:ℝ)⁻¹ ≤ (tolerance z:ℝ)⁻¹/(2*rows z) := by
  have := tolerance_pos z
  have := radius_pos z
  have := rows_pos z
  rw [div_eq_mul_inv,mul_right_comm,← add_one_mul,← div_eq_mul_inv,
    show (tolerance z:ℝ)⁻¹/(2*rows z) = 1/(2*rows z*tolerance z:ℝ) by ring,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (wave_bound hs) (by norm_num : (0:ℝ) ≤ 8)) 1)
    (by positivity)) ?_
  rw [show (8*(wave z:ℝ)+1)*(2*rows z*tolerance z) = 2*rows z*(8*wave z+1)*tolerance z by ring]
  exact_mod_cast (show 2*rows z*(8*wave z+1)*tolerance z ≤ radius z from Nat.le_add_left _ _)

theorem tolerance_good {r : ℕ} (hr : r ≤ rank z) :
    (r:ℝ)^2 * (tolerance z:ℝ)⁻¹ ≤ (signal z:ℝ)⁻¹ / 4 := by
  have := signal_pos z
  have := rank_pos z
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hr) 2) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [tolerance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  field_simp
  norm_num

theorem inner_small (z : ℕ) : (inner z:ℝ)⁻¹ ≤ 1/64 := by
  rw [← one_div]
  have h : 64 ≤ inner z := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem inner_signal :
    2*(inner z:ℝ)⁻¹ ≤ 1/4 * ((signal z:ℝ)⁻¹/4) := by
  have := signal_pos z
  have := inner_pos z
  have h : 32*signal z ≤ inner z := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  field_simp
  linarith [show 32*(signal z:ℝ) ≤ inner z by exact_mod_cast h]

theorem inner_primitive (hr : r ≤ rank z) :
    (inner z:ℝ)⁻¹ ≤ Lattice.primitiveRadius r (radius z:ℝ)⁻¹ := by
  have := radius_pos z
  have := inner_pos z
  have h : 8*9^r*radius z ≤ inner z :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))).trans
      (Nat.le_add_left _ _)
  rw [Lattice.primitiveRadius,show (radius z:ℝ)⁻¹/8/9^r = ((8*9^r*radius z:ℝ))⁻¹ by ring]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

theorem total_rank (z : ℕ) : rank z ≤ total z :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem total_four (z : ℕ) : 4 ≤ total z :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem total_correlation (hr : r ≤ rank z) (hd : total z ≤ D) :
    (D:ℝ)⁻¹ ≤ ((inner z:ℝ)⁻¹/100)^(2*r) * ((signal z:ℝ)⁻¹/2) := by
  have := inner_pos z
  have := signal_pos z
  have h : (100*inner z)^(2*r) * (2*signal z) ≤ total z :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
      (Nat.mul_le_mul_left _ hr))).trans (Nat.le_add_left _ _)
  rw [show (inner z:ℝ)⁻¹/100 = (100*inner z:ℝ)⁻¹ by rw [mul_inv]; ring,
    show (signal z:ℝ)⁻¹/2 = (2*signal z:ℝ)⁻¹ by rw [mul_inv]; ring,
    inv_pow,← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h.trans hd)

end SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
