module

public import SarnakK.CharBridgeStrip
public import SarnakK.CharBridgeBand

/-! # Smooth continuations of the logarithm and reciprocal outside the test region -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem mixed_square_smooth : ContDiff ℝ ∞ (fun z : V => mixedEmbedding.norm z ^ 2) := by
  simp_rw [mixedEmbedding.norm_apply,← Finset.prod_pow]
  apply contDiff_prod
  intro v _
  simp_rw [← pow_mul,mul_comm _ (2:ℕ),pow_mul]
  apply ContDiff.pow
  have h := (place_square_smooth v).comp (contDiff_id.add (contDiff_const (c:=(1:V))))
  simpa only [Function.comp_def,id_eq,add_sub_cancel_right] using h

def bandLog (z : V) :=
  Real.log (mixedEmbedding.norm z^2 +
    Real.smoothTransition (1 - ((2:ℝ)^dK * mixedEmbedding.norm z)^2))/2

theorem bandLog_smooth : ContDiff ℝ ∞ (fun z : V => bandLog z) := by
  unfold bandLog
  simp_rw [mul_pow]
  have h : ContDiff ℝ ∞ (fun z : V => mixedEmbedding.norm z^2) := mixed_square_smooth
  apply ContDiff.div_const
  apply ContDiff.log
  · exact h.add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul h)))
  intro z
  by_cases hz : mixedEmbedding.norm z = 0
  · simp [hz,Real.smoothTransition.one_of_one_le le_rfl]
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz)
      (Real.smoothTransition.nonneg _))

theorem bandLog_eq {z : V} (hz : z ∈ mixedBand K 2) :
    bandLog z = Real.log (mixedEmbedding.norm z) := by
  have h := (mixedBand_norm (by norm_num : (0:ℝ) < 2) hz).1
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at h
  have h1 : 1 ≤ ((2:ℝ)^dK * mixedEmbedding.norm z)^2 := by
    apply one_le_pow₀
    simpa only [mul_comm] using h
  rw [bandLog,Real.smoothTransition.zero_of_nonpos (by linarith),add_zero,Real.log_pow]
  push_cast
  ring

def safeInv (x : ℝ) :=
  (1 - Real.smoothTransition (4*x-1) + Real.smoothTransition (4*x-1)*x)⁻¹

theorem safeInv_eq {x : ℝ} (h : 1/2 ≤ x) : safeInv x = x⁻¹ := by
  rw [safeInv,Real.smoothTransition.one_of_one_le (by linarith),sub_self,zero_add,one_mul]

theorem safeInv_smooth : ContDiff ℝ ∞ safeInv := by
  unfold safeInv
  have ht : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (4*x-1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine (ContDiff.add (contDiff_const.sub ht) (ht.mul contDiff_id)).inv ?_
  intro x
  by_cases h : 4*x-1 ≤ 0
  · simp [Real.smoothTransition.zero_of_nonpos h]
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (mul_pos (Real.smoothTransition.pos_of_pos (not_le.mp h)) (by change 0 < x; linarith)))

end SarnakK.PrimeTransfer