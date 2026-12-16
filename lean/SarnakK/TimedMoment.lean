module

public import SarnakK.PredictionProduct

/-!
# Ordinary moments and exterior prediction

The time variable remains visible throughout conditioning. Only the
prediction at the origin must be approximable with each other site
removed. Translation moves this property to all integral sites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def TimedApprox (μ : Measure Y) : Prop :=
  ∀ r : K, r ≠ 0 →
    ExteriorProducts.Approx μ (omitting (timedBase K) timedSign r) (prediction μ 0)

def predictedMoment (μ : Measure Y) (s : Finset (𝓞 K)) : ℝ :=
  ∫ x, ∏ i ∈ s, prediction μ (i : K) x ∂μ

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
  {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

set_option maxHeartbeats 1200000 in
theorem TimedSamples.predict (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (ha : TimedApprox μ) (s : Finset (𝓞 K)) :
    (∫ x : Y, signProduct s x.2 ∂μ) = predictedMoment μ s := by
  let Z := ofStationary s μ timedSign (timedShift e) (fun _ => (1:ℂ))
    (timedBase_le K) timedSign_measurable
    (Eventually.of_forall fun x r => abs_readSign_le r x.2) (h.stationary hΩ hb hR)
    (timedBase_shift e) (fun _ _ => rfl) measurable_const (integrable_const _) ha
  let _ := Z.space
  let _ := Z.finite
  have he := ExteriorProducts.conditional_products_of_approx Z.μ s Z.M
    Z.sign Z.F Z.sub Z.bound Z.other Z.approx Z.intSign Z.cond Z.w Z.intWeight Z.visible
  change (∫ x, (1:ℂ) * ∏ i ∈ s, (timedSign (i : K) x : ℂ) ∂μ) =
      ∫ x, (1:ℂ) * ∏ i ∈ s, (prediction μ 0 (timedShift e i x) : ℂ) ∂μ at he
  have hi (i : ↥s) := h.prediction_shift hΩ hb hR i.val 0
  apply Complex.ofReal_injective
  unfold predictedMoment
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [one_mul] at he
  simp only [signProduct,Complex.ofReal_prod]
  refine he.trans (integral_congr_ae ((ae_all_iff.mpr hi).mono fun x hx => ?_))
  refine Finset.prod_congr rfl fun i hi' => ?_
  have hh := hx ⟨i,hi'⟩
  rw [zero_add] at hh
  exact congrArg Complex.ofReal hh

theorem TimedSamples.moment (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (ha : TimedApprox μ) (s : Finset (𝓞 K)) :
    Tendsto (fun j => evenAverage e Ω s (R j)) l (𝓝 (predictedMoment μ s)) := by
  letI := compactOrbit_borel K
  have ht := h.forget.moment s
  rw [integral_map measurable_snd.aemeasurable
    (continuous_signProduct s).measurable.aestronglyMeasurable, h.predict hΩ hb hR ha s] at ht
  exact ht

end SarnakK.OrdinaryLaw
