module

public import SarnakK.RealizeKThreeCost

/-!
# Exact reciprocals for the order-three spectrum and density
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Cost
open scoped Classical

variable {z : ℕ}

theorem power_pos (hz : 0 < z) : 0 < power z := by unfold power; positivity
theorem energy_pos (hz : 0 < z) : 0 < energy z := by
  have := power_pos hz
  unfold energy
  positivity
theorem subset_pos (hz : 0 < z) : 0 < subset z := by
  have := energy_pos hz
  unfold subset
  positivity
theorem signal_pos (hz : 0 < z) : 0 < signal z := by
  have := subset_pos hz
  have := power_pos hz
  unfold signal
  positivity
theorem rows_pos (hz : 0 < z) : 0 < rows z := by
  have := signal_pos hz
  unfold rows
  positivity
theorem rank_pos (z : ℕ) : 0 < rank z := Nat.succ_pos _
theorem tolerance_pos (hz : 0 < z) : 0 < tolerance z := by
  have := signal_pos hz
  have := rank_pos z
  unfold tolerance
  positivity
theorem steps_pos (hz : 0 < z) : 0 < steps z := by
  have := signal_pos hz
  have := tolerance_pos hz
  unfold steps
  positivity
theorem radius_pos (hz : 0 < z) : 0 < radius z := by
  have := rows_pos hz
  have := steps_pos hz
  unfold radius
  positivity
theorem inner_pos (z : ℕ) : 0 < inner z := by unfold inner; positivity

theorem power_inv (z : ℕ) : ((4*z:ℝ)⁻¹)^8 = (power z : ℝ)⁻¹ := by
  rw [power,inv_pow]
  push_cast
  rfl

theorem energy_inv (z : ℕ) :
    ((power z:ℝ)⁻¹/2 * ((power z:ℝ)⁻¹/2))^4 = (energy z : ℝ)⁻¹ := by
  rw [energy,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← inv_pow,mul_inv]
  ring

theorem subset_inv (z : ℕ) :
    localDensity ((power z:ℝ)⁻¹) = (subset z:ℝ)⁻¹ := by
  rw [localDensity,energy_inv,freimanDensity,subset]
  push_cast
  rw [show (energy z:ℝ)⁻¹/8 = (8*energy z:ℝ)⁻¹ by rw [mul_inv]; ring,
    show (2:ℝ)^45 / ((energy z:ℝ)⁻¹)^19 = 2^45 * (energy z:ℝ)^19 by
      rw [inv_pow,div_inv_eq_mul],
    div_inv_eq_mul,div_eq_mul_inv,mul_inv,mul_comm]
  norm_num [mul_inv]
  rw [mul_comm _ ((1/8:ℝ) * (energy z:ℝ)⁻¹),mul_comm (1/8:ℝ)]

theorem signal_inv (z : ℕ) :
    (subset z:ℝ)⁻¹ * ((power z:ℝ)⁻¹/2) = (signal z:ℝ)⁻¹ := by
  rw [signal,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_inv,mul_inv]
  ring

theorem rank_base (z : ℕ) {s : ℕ} (hs : (s:ℝ) ≤ 8 / ((subset z:ℝ)⁻¹)^3) :
    s + rows z + 1 ≤ rank z := by
  rw [inv_pow,div_inv_eq_mul] at hs
  have h : s ≤ 8*subset z^3 := by exact_mod_cast hs
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

end SarnakK.Hecke.CoordinateInverse.Derivative.Cost
