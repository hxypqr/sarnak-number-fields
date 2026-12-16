module

public import SarnakK.AnalyticKSeries
public import Mathlib.Analysis.Convolution

/-! # Mellin transforms as weighted additive convolutions in logarithmic coordinates -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology MeasureTheory
open scoped Classical Convolution

def mellinTilt (s : ℂ) (f : ℝ → ℂ) (x : ℝ) := exp (s*x) * f x

theorem mellinTilt_weight (s a : ℂ) (f : ℝ → ℂ) :
    mellinTilt s (mellinTilt a f) = mellinTilt (s+a) f := by
  ext x
  simp only [mellinTilt,add_mul,exp_add,mul_assoc]

theorem mellinTilt_convolution (s : ℂ) (f g : ℝ → ℂ) :
    mellinTilt s (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) =
      (mellinTilt s f ⋆[ContinuousLinearMap.mul ℂ ℂ] mellinTilt s g) := by
  funext x
  rw [mellinTilt,convolution_mul,convolution_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [mellinTilt,ofReal_sub,mul_sub,exp_sub]
  field_simp [exp_ne_zero]

private theorem exp_image : Real.exp '' univ = Ioi 0 := by rw [image_univ,Real.range_exp]

private theorem exp_change (f : ℝ → ℂ) (s : ℂ) (x : ℝ) :
    |Real.exp x| • ((Real.exp x:ℂ) ^ (s - 1) • f (Real.exp x)) =
      mellinTilt s (fun y => f (Real.exp y)) x := by
  have hp := Real.exp_pos x
  rw [abs_of_pos hp,← Complex.coe_smul,← mul_smul,smul_eq_mul,mellinTilt]
  congr 1
  conv_lhs => lhs; rw [← cpow_one (Real.exp x:ℂ)]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hp.ne'),cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr hp.ne'),← ofReal_log hp.le, Real.log_exp]
  congr 1
  ring

theorem mellin_log (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ y : ℝ, mellinTilt s (fun x => f (Real.exp x)) y := by
  rw [mellin,← exp_image,integral_image_eq_integral_abs_deriv_smul (f':=Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn,setIntegral_univ]
  simp_rw [exp_change]

theorem mellin_convergent_log (f : ℝ → ℂ) (s : ℂ) :
    MellinConvergent f s ↔ Integrable (mellinTilt s (fun x => f (Real.exp x))) := by
  rw [MellinConvergent,← exp_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f':=Real.exp)
      MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      Real.exp_injective.injOn,integrableOn_univ]
  simp_rw [exp_change]

/-- Boundedness and continuity are carried along to control the theta series
pointwise as well as in the integral. -/
structure LogMoment (f : ℝ → ℂ) (s z : ℂ) : Prop where
  integrable : Integrable (mellinTilt s f)
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖mellinTilt s f y‖ ≤ B
  continuous : Continuous (mellinTilt s f)
  value : (∫ x, mellinTilt s f x) = z

theorem LogMoment.convolution {f g : ℝ → ℂ} {s z w : ℂ}
    (hf : LogMoment f s z) (hg : LogMoment g s w) :
    LogMoment (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) s (z*w) := by
  obtain ⟨B,hB,hb⟩ := hg.bounded
  have hbg : BddAbove (range fun x => ‖mellinTilt s g x‖) := by
    exact ⟨B,by rintro _ ⟨x,rfl⟩; exact hb x⟩
  constructor <;> rw [mellinTilt_convolution]
  · exact hf.integrable.integrable_convolution _ hg.integrable
  · refine ⟨∫ x, ‖mellinTilt s f x‖ * B,integral_nonneg (fun _ => by positivity),fun y => ?_⟩
    rw [convolution_mul]
    refine norm_integral_le_of_norm_le (hf.integrable.norm.mul_const B)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · exact hbg.continuous_convolution_right_of_integrable _ hf.integrable hg.continuous
  rw [integral_convolution _ hf.integrable hg.integrable,hf.value,hg.value]
  rfl

end SarnakK.Hecke
