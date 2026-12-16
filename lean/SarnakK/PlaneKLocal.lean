module

public import SarnakK.CharBridgeChart
public import SarnakK.CharBridgeShifted
public import SarnakK.RaisingBridgeProfiles
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local Lipschitz bounds for the mixed logarithmic chart
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

theorem chart_log_diff {x y : ℂ} (hx : ‖x-1‖ ≤ 1/2) (hy : ‖y-1‖ ≤ 1/2) :
    ‖x.log-y.log‖ ≤ 2 * ‖x-y‖ := by
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall 1 (1/2)) :
      z ∈ Complex.slitPlane ∧ ‖z⁻¹‖ ≤ 2 := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hre := (Complex.abs_re_le_norm (z-1)).trans hz
    rw [Complex.sub_re,Complex.one_re] at hre
    have hp : 1/2 ≤ z.re := by linarith [(abs_le.mp hre).1]
    refine ⟨Or.inl (by linarith),?_⟩
    have hn : 1/2 ≤ ‖z‖ := hp.trans (Complex.re_le_norm z)
    rw [norm_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖z‖)]
    linarith
  exact (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => z⁻¹) (fun z hz => (Complex.hasDerivAt_log (hb z hz).1).hasDerivWithinAt)
    (fun z hz => (hb z hz).2) (by rwa [Metric.mem_closedBall,dist_eq_norm])
    (by rwa [Metric.mem_closedBall,dist_eq_norm])

theorem chart_place_diff (v : InfinitePlace K) (x y : V) :
    |normAtPlace v x - normAtPlace v y| ≤ ‖x-y‖ := by
  have h := place_norm_shift v x y
  have h' := place_norm_shift v y x
  rw [dist_comm] at h'
  rw [← dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem chart_angle_diff (v : {v : InfinitePlace K // v.IsComplex}) (x y : V) :
    ‖x.2 v - y.2 v‖ ≤ ‖x-y‖ :=
  (norm_le_pi_norm (x-y).2 v).trans (norm_snd_le _)

theorem logCoord_diff {x y : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) (hy : ‖y.val-1‖ ≤ 1/2)
    (j : J) : |logCoord x j - logCoord y j| ≤ 2*‖x.val-y.val‖ := by
  unfold logCoord
  cases coordEquiv K j with
  | inl v =>
    have hp (z : Vˣ) (hz : ‖z.val-1‖ ≤ 1/2) :
        ‖(normAtPlace v z.val:ℂ)-1‖ ≤ 1/2 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa using (chart_place_diff v z.val 1).trans hz
    have hh := chart_log_diff (hp x hx) (hp y hy)
    rw [← Complex.ofReal_log (unitPlace_pos x v).le,← Complex.ofReal_log (unitPlace_pos y v).le,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (chart_place_diff _ _ _) (by norm_num))
  | inr v =>
    have hh := chart_log_diff ((chart_angle_diff v x.val 1).trans hx)
      ((chart_angle_diff v y.val 1).trans hy)
    have h := Complex.abs_im_le_norm ((x.val.2 v).log - (y.val.2 v).log)
    rw [Complex.sub_im,Complex.log_im,Complex.log_im] at h
    exact h.trans (hh.trans (mul_le_mul_of_nonneg_left (chart_angle_diff _ _ _) (by norm_num)))

theorem logCoord_one (j : J) : logCoord (1:Vˣ) j = 0 := by
  unfold logCoord
  cases coordEquiv K j <;> simp

theorem exp_dist (a b : ℝ) :
    ‖(Circle.exp a:ℂ) - (Circle.exp b:ℂ)‖ ≤ |a-b| := by
  rw [← circle_distance,← Circle.exp_sub,Circle.coe_exp,mul_comm _ Complex.I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The local modulus does not depend on which logarithmic branches occur outside the ball. -/
theorem chart_wave_diff {W : J → ℝ} {M : ℝ} (hm : 0 ≤ M) (hw : ∀ j, |W j| ≤ M)
    {x y : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) (hy : ‖y.val-1‖ ≤ 1/2) :
    ‖(Circle.exp (∑ j, W j * logCoord x j):ℂ) -
      (Circle.exp (∑ j, W j * logCoord y j):ℂ)‖ ≤
        (dK:ℝ) * (M * (2*‖x.val-y.val‖)) := by
  refine (exp_dist _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, M * (2*‖x.val-y.val‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hw _) (logCoord_diff hx hy j) (abs_nonneg _) hm
    _ = _ := by simp

end SarnakK.PrimeTransfer.ArchPeriod
