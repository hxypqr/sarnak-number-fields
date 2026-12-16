module

public import SarnakK.PrefixBridgeObservation

/-!
# Restriction to a prefix dilation

The lower law is fixed. Each prefix may have its own upper law
and its own larger window. The mark attached to the multiplier
disappears after pulling the restricted integral back. The other
marks survive unchanged when they ignore that multiplier.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {ι : Type}
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} (D : PrefixBundle e ι)
    {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def PrefixBundle.payload (p : 𝓞 K) (ν : Measure Y) (i : ι) (y : Y) : ℝ :=
  D.w i y * (D.C i (timedDilate e p y) + prediction ν 0 y)^2

theorem PrefixBundle.payload_measurable (p : 𝓞 K) (ν : Measure Y) (i : ι) :
    Measurable (D.payload p ν i) := by
  let _ := timed_borel K
  exact (D.wmeas i).mul ((((D.meas i).comp (continuous_timedDilate e p).measurable).add
    (prediction_measurable ν 0)).pow_const 2)

def PrefixBundle.windowError (p : 𝓞 K) (ν : Measure Y) (i : ι) (y : Y) : ℝ :=
  markBase e (D.d i) (timedData K y) * D.payload p ν i y

theorem PrefixBundle.window_integrable (p : 𝓞 K) (i : ι) :
    Integrable (D.windowError p ν i) ν := by
  have hm := ((measurable_markBase e (D.d i)).comp (measurable_timedData K)).mul
    (D.payload_measurable p ν i)
  refine (integrable_const (μ := ν) (D.cap i * (2:ℝ)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [prediction_bound ν 0] with y hy
  have hn : 0 ≤ D.payload p ν i y := mul_nonneg (D.nonneg i y) (sq_nonneg _)
  rw [windowError,Real.norm_of_nonneg (mul_nonneg (markBase_nonneg _ _ _) hn)]
  refine (mul_le_of_le_one_left hn (markBase_le_one _ _ _)).trans ?_
  unfold payload
  refine mul_le_mul (D.bounded i y) ?_ (sq_nonneg _) ((D.nonneg i y).trans (D.bounded i y))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
    (by linarith only [hy,D.unit i (timedDilate e p y)])) 2

theorem prefix_sign_sq {s : ℝ} (hs : s*s = 1) (a b : ℝ) :
    (-s * a - b)^2 = (a + s*b)^2 := by
  have hx : -s*a-b = -s*(a+s*b) := by
    rw [mul_add,← mul_assoc,neg_mul s s,hs]
    ring
  rw [hx,mul_pow,neg_sq,show s^2 = 1 by rw [sq,hs],one_mul]

set_option maxHeartbeats 900000 in
theorem PrefixBundle.pull_window (p : 𝓞 K) (i : ι)
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hs : Ω ⊆ (timeMul e (D.d i)) ⁻¹' Ψ)
    (hw : ∀ᵐ y ∂μ, D.w i (timedDilate e (D.d i) y) = D.w i y) :
    (∫ y, D.error μ p i y ∂μ) ≤ ∫ y, D.windowError p ν i y ∂ν := by
  have hr := h.masked_map hb hR hν hΨ (D.ne i) hs (D.payload p ν i)
    (D.payload_measurable p ν i)
  have he : (∫ y, D.error μ p i y ∂μ) =
      ∫ y, D.payload p ν i (timedDilate e (D.d i) y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hw,h.lift_prediction hb hR hν hΨ (D.ne i) hs 0] with y hy hf
    rw [mul_zero] at hf
    unfold error word payload
    rw [hy,hf,timedDilate_mul,timedDilate_mul,mul_comm p (D.d i),
      prefix_sign_sq (liouville_sign_mul (D.ne i))]
  rw [he,← hr]
  have ht (y : Y) : 0 ≤ timeMask e Ω (D.d i) y.1 := by
    rw [timeMask,dite_eq_left (D.ne i),Set.indicator]
    split <;> norm_num
  have hp (y : Y) : 0 ≤ D.payload p ν i y := mul_nonneg (D.nonneg i y) (sq_nonneg _)
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (markBase_nonneg _ _ _) (mul_nonneg (ht y) (hp y)))
    (D.window_integrable p i) ?_
  filter_upwards with y
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hp y) (abs_le.mp (timeMask_bound _ _ _ _)).2)
    (markBase_nonneg _ _ _)

end SarnakK.OrdinaryLaw
