module

public import SarnakK.RealizeKThreeScales
public import SarnakK.RealizeKLatticeQuadratic

/-!
# Inner cutoff and final correlation accounting
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Cost
open scoped Classical

variable {z r D : ℕ}

theorem inner_small (z : ℕ) : (inner z:ℝ)⁻¹ ≤ 1/64 := by
  rw [← one_div]
  have h : 64 ≤ inner z := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem inner_signal (hz : 0 < z) :
    2*(inner z:ℝ)⁻¹ ≤ 1/4 * ((signal z:ℝ)⁻¹/4) := by
  have := signal_pos hz
  have := inner_pos z
  have h : 32*signal z ≤ inner z := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  field_simp
  linarith [show 32*(signal z:ℝ) ≤ inner z by exact_mod_cast h]

theorem inner_primitive (hz : 0 < z) (hr : r ≤ rank z) :
    (inner z:ℝ)⁻¹ ≤ Lattice.primitiveRadius r (radius z:ℝ)⁻¹ := by
  have := radius_pos hz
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

theorem total_correlation (hz : 0 < z) (hr : r ≤ rank z) (hd : total z ≤ D) :
    (D:ℝ)⁻¹ ≤ ((inner z:ℝ)⁻¹/100)^(2*r) * ((signal z:ℝ)⁻¹/2) := by
  have := inner_pos z
  have := signal_pos hz
  have h : (100*inner z)^(2*r) * (2*signal z) ≤ total z :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
      (Nat.mul_le_mul_left _ hr))).trans (Nat.le_add_left _ _)
  rw [show (inner z:ℝ)⁻¹/100 = (100*inner z:ℝ)⁻¹ by rw [mul_inv]; ring,
    show (signal z:ℝ)⁻¹/2 = (2*signal z:ℝ)⁻¹ by rw [mul_inv]; ring,
    inv_pow,← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h.trans hd)

end SarnakK.Hecke.CoordinateInverse.Derivative.Cost
