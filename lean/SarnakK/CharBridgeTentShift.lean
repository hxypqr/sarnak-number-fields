module

public import SarnakK.CharBridgeTent

/-! # Translation modulus for the local tent density -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter Topology

theorem inv_distance {x : Vˣ} (h : ‖x.val-1‖ ≤ 1/2) :
    ‖(x⁻¹).val - 1‖ ≤ 2*‖x.val-1‖ := by
  have ht : ‖(x⁻¹).val - 1‖ ≤ (‖(x⁻¹).val - 1‖ + 1)*‖x.val-1‖ := by
    have hn := norm_add_le ((x⁻¹).val - 1) (1:V)
    rw [sub_add_cancel,norm_one] at hn
    have he : (x⁻¹).val - 1 = (x⁻¹).val * (1-x.val) := by
      rw [mul_sub,mul_one,show (x⁻¹).val*x.val = 1 from x.inv_val]
    calc
      _ = ‖(x⁻¹).val * (1-x.val)‖ := congrArg norm he
      _ ≤ ‖(x⁻¹).val‖ * ‖1-x.val‖ := norm_mul_le _ _
      _ ≤ _ := by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg ((x⁻¹).val - 1))]

namespace ArchPeriod
variable (R : ArchPeriod K)

theorem tent_shift {r : ℝ} (hr : r ≤ 1) (u : Vˣ) (hu : ‖u.val-1‖ ≤ 1/2) (z : R.Torus) :
    |R.tent r (R.project u * z) - R.tent r z| ≤ 4 * ‖u.val-1‖ := by
  have h := R.tent_right hr u⁻¹ (R.project u*z)
  rw [map_inv,inv_mul_cancel_left] at h
  exact abs_le.mpr ⟨by linarith [R.tent_right hr u z,norm_nonneg (u.val-1)],
    by linarith [inv_distance hu]⟩

theorem tent_continuous {r : ℝ} (hr : r ≤ 1) : Continuous (R.tent r) := by
  refine (QuotientGroup.isQuotientMap_mk R.periods).continuous_iff.mpr ?_
  change Continuous (fun u : Vˣ => R.tent r (R.project u))
  rw [continuous_iff_continuousAt]
  intro u
  have hc : Continuous (fun v : Vˣ => ‖(v/u).val - 1‖) :=
    by fun_prop
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h₀ : ‖(u/u).val-1‖ < min (1/2) (ε/4) := by
    rw [div_self',Units.val_one,sub_self,norm_zero]
    exact lt_min (by norm_num) (by positivity)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with v hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv
  have h := R.tent_shift hr (v/u) h₁.le (R.project u)
  rw [map_div,div_mul_cancel] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h (by linarith)

end ArchPeriod
end SarnakK.PrimeTransfer
