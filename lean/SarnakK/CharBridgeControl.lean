module

public import SarnakK.CharBridgeDistance

/-! # Controlling angular and norm coordinates near the identity -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem radius_upper (x : V) : radius x ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (Module.finrank_pos : 0 < dK).ne' (norm_nonneg _)
  rw [radius_pow,mixedEmbedding.norm_apply,← InfinitePlace.sum_mult_eq (K:=K),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (normAtPlace_nonneg v x) _)
    fun v hv => pow_le_pow_left₀ (normAtPlace_nonneg _ _) ?_ _
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun v => normAtPlace v x) hv

theorem radius_inv (x : Vˣ) : radius (x⁻¹).val = (radius x.val)⁻¹ := by
  have h : (x⁻¹).val*x.val = 1 := x.inv_val
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← radius_mul,h,radius,map_one,Real.one_rpow]

theorem radius_distance (x : Vˣ) :
    radius x.val - 1 ≤ ‖x.val-1‖ := by
  have h := norm_add_le (x.val-1) (1:V)
  rw [sub_add_cancel,norm_one] at h
  linarith [radius_upper x.val]

theorem normLog_distance {x : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) :
    |Real.log (mixedEmbedding.norm x.val)| ≤ (dK:ℝ) * (2*‖x.val-1‖) := by
  rw [← radius_pow,Real.log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp := radius_pos (unitNorm_pos x).ne'
  have h₁ := (Real.log_le_sub_one_of_pos hp).trans (radius_distance x)
  have h₂ := (Real.log_le_sub_one_of_pos (radius_pos (unitNorm_pos x⁻¹).ne')).trans
    ((radius_distance x⁻¹).trans (inv_distance hx))
  rw [radius_inv,Real.log_inv] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith [norm_nonneg (x.val-1)]⟩

theorem direction_distance {x : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) :
    ‖(direction x.val).val.val-1‖ ≤ 4*‖x.val-1‖ := by
  let b := (radius x.val)⁻¹
  have hb : 0 < b := inv_pos.mpr (radius_pos (unitNorm_pos x).ne')
  have ht : b-1 ≤ 2*‖x.val-1‖ := by
    unfold b
    rw [← radius_inv]
    exact (radius_distance x⁻¹).trans (inv_distance hx)
  have hl : 1-b ≤ ‖x.val-1‖ := by
    have ha := Real.one_sub_inv_le_log_of_pos (radius_pos (unitNorm_pos x).ne')
    exact ha.trans ((Real.log_le_sub_one_of_pos (radius_pos (unitNorm_pos x).ne')).trans
      (radius_distance x))
  have hbe : |b-1| ≤ 2*‖x.val-1‖ := abs_le.mpr
    ⟨by linarith [norm_nonneg (x.val-1)],ht⟩
  rw [direction_val (unitNorm_pos x).ne']
  change ‖b • x.val - 1‖ ≤ _
  rw [show b • x.val - 1 = b • (x.val-1) + (b-1) • (1:V) by
    rw [smul_sub,sub_smul,one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [_root_.norm_smul,_root_.norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hb,norm_one]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : b ≤ 2) (norm_nonneg (x.val-1))]

end SarnakK.PrimeTransfer
