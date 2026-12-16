module

public import SarnakK.SeedCylinder
public import SarnakK.CommonSource

/-!
# Common lower window for the first dictionary

The weight is the unnormalised divisibility indicator. On its slice the
error is exactly the square error of the original cylinder on the inverse
window. Enlarging this window to a common set can only increase that error.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.OrdinaryLaw
open NumberField Filter MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {J : Finset K}
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {p : 𝓞 K}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def seedError (e : Coordinates K) (μ : Measure Y) (hp : p ≠ 0)
    (f : D × (↥J → ℝ) → ℝ) (y : Y) : ℝ :=
  markBase e p (timedData K y) * (seedRead e hp f y - prediction μ 0 y)^2

theorem seedError_nonneg (e : Coordinates K) (μ : Measure Y) (hp : p ≠ 0)
    (f : D × (↥J → ℝ) → ℝ) (y : Y) : 0 ≤ seedError e μ hp f y :=
  mul_nonneg (markBase_nonneg _ _ _) (sq_nonneg _)

theorem seedError_integrable (e : Coordinates K) (μ : Measure Y) [IsFiniteMeasure μ]
    (hp : p ≠ 0) {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    Integrable (seedError e μ hp f) μ := by
  have hm := (measurable_markBase e p).comp (measurable_timedData K)
  have hg := ((seedRead_measurable e hp hf).sub (prediction_measurable μ 0)).pow_const 2
  refine (integrable_const (μ := μ) (4:ℝ)).mono' (hm.mul hg).aestronglyMeasurable ?_
  filter_upwards [prediction_bound μ 0] with y hy
  rw [Real.norm_of_nonneg (seedError_nonneg _ _ _ _ _)]
  refine (mul_le_of_le_one_left (sq_nonneg _) (markBase_le_one _ _ _)).trans ?_
  have ha : |seedRead e hp f y - prediction μ 0 y| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [seedRead_bound e hp hb y,hy])
  simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) ha 2

set_option maxHeartbeats 900000 in
theorem TimedSamples.seedError_eq (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hp : p ≠ 0) (hν : TimedSamples e ((timeMul e p) ⁻¹' Ω) R (U : Filter ℕ) ν)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) :
    (∫ y, seedError e μ hp f y ∂μ) = ∫ z, (fitWord f z - prediction ν 0 z)^2 ∂ν := by
  unfold seedError
  rw [h.marked_integral hΩ hR hp hν (fun y => (seedRead e hp f y - prediction μ 0 y)^2)
    (((seedRead_measurable e hp hf).sub (prediction_measurable μ 0)).pow_const 2)]
  refine integral_congr_ae ?_
  filter_upwards [h.prediction_dilate hΩ hR hp hν 0,hν.seedRead_dilate hp f] with z hz hu
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,zero_div] at hz
  rw [hu,hz,← mul_sub,mul_pow,show weight .liouville p ^ 2 = 1 by
    rw [sq,liouville_sign_mul hp],one_mul]

set_option maxHeartbeats 1200000 in
theorem TimedSamples.seedError_le (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hp : p ≠ 0) (hs : (timeMul e p) ⁻¹' Ω ⊆ Ψ)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) (hF : ∀ u, |f u| ≤ 1) :
    (∫ y, seedError e μ hp f y ∂μ) ≤ ∫ z, (fitWord f z - prediction ν 0 z)^2 ∂ν := by
  obtain ⟨ξ,hξ,_⟩ := timed_limit e _ (timeMul_preimage_bounded e hp hΩ) R U hR
  have hf' := timeMul_preimage_null e hp hb
  have hle : (ξ : Measure Y) ≤ ν := by
    rw [← hξ.restrict hΨ hs hf' hR hν]
    exact Measure.restrict_le_self
  have hi : Integrable (fun z => (fitWord f z - prediction ν 0 z)^2) ν := by
    refine (integrable_const (μ := ν) (4:ℝ)).mono'
      (((fitWord_measurable hf).sub (prediction_measurable ν 0)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [prediction_bound ν 0] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha : |fitWord f z - prediction ν 0 z| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [show |fitWord f z| ≤ 1 from hF _,hz])
    simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [h.seedError_eq hΩ hR hp hξ hf]
  refine le_trans ?_ (integral_mono_measure hle (Eventually.of_forall fun _ => sq_nonneg _) hi)
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [hξ.predict_restrict hΨ hs hf' hR hν 0] with z hz
  rw [hz]

end SarnakK.OrdinaryLaw
