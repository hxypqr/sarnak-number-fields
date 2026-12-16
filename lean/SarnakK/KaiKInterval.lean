module

public import SarnakK.RealizeKShift
public import SarnakK.InverseOrders

/-!
# Normalization of the Gowers norm on a positive interval

The denominator is the norm of the interval indicator, computed in
the same cyclic group as the numerator. Any ambient modulus at least
twice the length gives the same result, including the larger moduli
of Leng, Sah and Sawhney, Definition 1.1.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open scoped Classical BigOperators

def projection (M : ℕ) := (Int.castRingHom (ZMod M)).toAddMonoidHom

def intervalNorm (N M s : ℕ) [NeZero M] (f : ℤ → ℂ) : ℝ :=
  (gowersPower s (extendZero (positiveInterval N) (projection M) f)) ^
    (((2:ℝ)^(s+1))⁻¹) /
  (gowersPower s (extendZero (positiveInterval N) (projection M) (fun _ => (1:ℂ)))) ^
    (((2:ℝ)^(s+1))⁻¹)

theorem projection_preserves {N M : ℕ} (hM : 2*N ≤ M) :
    PreservesDiff (positiveInterval N) (projection M) := by
  intro x hx y hy z hz w hw he
  simp only [positiveInterval, Finset.mem_Icc] at hx hy hz hw
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x-y) (z-w) M).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

theorem indicator_pos {N M : ℕ} [NeZero M] (hN : 0 < N) (hM : 2*N ≤ M) (s : ℕ) :
    0 < gowersPower s (extendZero (positiveInterval N) (projection M) (fun _ => (1:ℂ))) := by
  have hB : (positiveInterval N).Nonempty :=
    ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by exact_mod_cast hN⟩⟩
  have h := gowersPower_extendZero_eq (projection_preserves hM) s (fun _ => 1)
  simp only [Complex.ofReal_one,Finset.prod_const_one,Finset.sum_const,
    nsmul_eq_mul,mul_one] at h
  have hc := Finset.card_pos.mpr (cubesIn_nonempty hB (s+1))
  rw [h]
  positivity

theorem interval_norm_eq {N M s : ℕ} [NeZero M] (hN : 0 < N) (hM : 2*N ≤ M)
    (f : ℤ → ℝ) :
    intervalNorm N M s (fun n => (f n:ℂ)) = boxUniformity (positiveInterval N) (s+1) f := by
  have hi := indicator_pos hN hM s
  have hx := boxUniformity_nonneg (positiveInterval N) (Nat.succ_pos s) f
  rw [intervalNorm,zero_extension_ratio (projection_preserves hM),
    Real.mul_rpow hi.le (pow_nonneg hx _),← Real.rpow_natCast_mul hx,
    Nat.cast_pow,Nat.cast_ofNat,mul_inv_cancel₀ (by positivity),Real.rpow_one,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hi _).ne']

end SarnakK.Hecke.CoordinateInverse.Lie
