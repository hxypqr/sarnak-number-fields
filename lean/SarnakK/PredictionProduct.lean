module

public import SarnakK.PredictionLaw

/-!
# Products of predictions on a dilated slice

The source and target windows use the same dilation sequence. An even
number of signs eliminates the multiplier. The full arithmetic field is
available for the shifts, including the quotients by the multiplier.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem prediction_measurable (μ : Measure Y) (r : K) : Measurable (prediction μ r) := by
  have hm : StronglyMeasurable[omitting (timedBase K) timedSign r] (prediction μ r) :=
    stronglyMeasurable_condExp
  exact hm.measurable.mono (omitting_le (timedBase_le K) timedSign_measurable r) le_rfl

theorem prediction_bound (μ : Measure Y) [IsFiniteMeasure μ] (r : K) :
    ∀ᵐ x ∂μ, |prediction μ r x| ≤ 1 := by
  let M := omitting (timedBase K) timedSign r
  have hm := omitting_le (timedBase_le K) timedSign_measurable r
  have hi := timedSign_integrable μ r
  have hx (x : Y) : |timedSign r x| ≤ 1 := abs_readSign_le r x.2
  have hl := condExp_mono (m := M) (integrable_const (-1 : ℝ)) hi
    (Eventually.of_forall fun x => (abs_le.mp (hx x)).1)
  have hu := condExp_mono (m := M) hi (integrable_const (1 : ℝ))
    (Eventually.of_forall fun x => (abs_le.mp (hx x)).2)
  have hm' : M ≤ (inferInstance : MeasurableSpace Y) := hm
  rw [condExp_const hm'] at hl hu
  filter_upwards [hl,hu] with x h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.dilate_product (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R l atTop)
    {a : 𝓞 K} (ha : a ≠ 0) (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R l ν)
    {ι : Type} (s : Finset ι) (he : Even s.card) (u : ι → K) :
    (∫ x in timedSlice e a ha, ∏ i ∈ s, prediction μ ((a : K) * u i) x ∂μ) =
      ∫ x, ∏ i ∈ s, prediction ν (u i) x ∂ν := by
  have hd := h.dilation hΩ hR ha hν
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have hg : Measurable (fun x => ∏ i ∈ s, prediction μ ((a : K) * u i) x) :=
    Finset.measurable_prod (f := fun i => prediction μ ((a : K) * u i)) s
      (fun i _ => prediction_measurable μ _)
  rw [← hd.map_eq, integral_map hd.measurable.aemeasurable hg.aestronglyMeasurable]
  have hi (i : ↥s) := h.prediction_dilate hΩ hR ha hν ((a : K) * u i.val)
  have hc : weight .liouville a ^ s.card = 1 := by
    obtain ⟨m,hm⟩ := he
    rw [hm,← two_mul,pow_mul,sq,liouville_sign_mul ha,one_pow]
  refine integral_congr_ae ((ae_all_iff.mpr hi).mono fun x hx => ?_)
  calc
    _ = ∏ i ∈ s, weight .liouville a * prediction ν (u i) x := by
      refine Finset.prod_congr rfl fun i hi' => ?_
      have hh := hx ⟨i,hi'⟩
      change prediction μ ((a : K) * u i) (timedDilate e a x) =
        weight .liouville a * prediction ν ((a : K) * u i / a) x at hh
      rw [mul_div_cancel_left₀ _ ha'] at hh
      exact hh
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,hc,one_mul]

end SarnakK.OrdinaryLaw
