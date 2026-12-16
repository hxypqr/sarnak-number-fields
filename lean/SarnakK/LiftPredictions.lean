module

public import SarnakK.TimeMask

/-!
# Predictions on a larger window

The conditional expectation on the larger window is restricted
before evaluating the sign rule. This permits one common target
measure for all the multipliers in a finite box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.lift_prediction (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    {p : 𝓞 K} (hp : p ≠ 0) (hs : Ω ⊆ (timeMul e p) ⁻¹' Ψ) (r : K) :
    ∀ᵐ y ∂μ, prediction ν ((p : K) * r) (timedDilate e p y) =
      weight .liouville p * prediction μ r y := by
  have ht := timeMul_preimage_bounded e hp hΨ
  obtain ⟨ρ,hρ,_⟩ := timed_limit e _ ht R U hR
  have hle : μ ≤ (ρ : Measure Y) := by
    rw [← h.restrict ht hs hb hR hρ]
    exact Measure.restrict_le_self
  have hd := hν.prediction_dilate hΨ hR hp hρ ((p : K) * r)
  have hp' : (p : K) ≠ 0 := by exact_mod_cast hp
  rw [mul_div_cancel_left₀ _ hp'] at hd
  filter_upwards [ae_mono hle hd,h.predict_restrict ht hs hb hR hρ r] with y hy he
  exact hy.trans (congrArg (fun a : ℝ => weight .liouville p * a) he)

theorem TimedSamples.lift_product (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    {p : 𝓞 K} (hp : p ≠ 0) (hs : Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    {ι : Type} (s : Finset ι) (he : Even s.card) (u : ι → K) :
    (∫ x, markBase e p (timedData K x) * (timeMask e Ω p x.1 *
      ∏ i ∈ s, prediction ν ((p : K) * u i) x) ∂ν) =
      ∫ y, ∏ i ∈ s, prediction μ (u i) y ∂μ := by
  have hg : Measurable (fun x => ∏ i ∈ s, prediction ν ((p : K) * u i) x) :=
    Finset.measurable_prod (f := fun i => prediction ν ((p : K) * u i)) s
      (fun i _ => prediction_measurable ν _)
  rw [h.masked_map hb hR hν hΨ hp hs _ hg]
  have hi (i : ↥s) := h.lift_prediction hb hR hν hΨ hp hs (u i.val)
  have hc : weight .liouville p ^ s.card = 1 := by
    obtain ⟨m,hm⟩ := he
    rw [hm,← two_mul,pow_mul,sq,liouville_sign_mul hp,one_pow]
  refine integral_congr_ae ((ae_all_iff.mpr hi).mono fun y hy => ?_)
  calc
    _ = ∏ i ∈ s, weight .liouville p * prediction μ (u i) y :=
      Finset.prod_congr rfl fun i hi' => hy ⟨i,hi'⟩
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,hc,one_mul]

theorem TimedSamples.recentre (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (s : Finset (𝓞 K)) (j : 𝓞 K) :
    (∫ y, ∏ t ∈ s, prediction μ ((t : K) - j) y ∂μ) = predictedMoment μ s := by
  have ht := h.stationary hΩ hb hR (-j)
  have hg : Measurable (fun y => ∏ t ∈ s, prediction μ (t : K) y) :=
    Finset.measurable_prod (f := fun t : 𝓞 K => prediction μ (t : K)) s
      (fun _ _ => prediction_measurable μ _)
  have he := integral_map (μ := μ) ht.measurable.aemeasurable hg.aestronglyMeasurable
  rw [ht.map_eq] at he
  have hi (t : ↥s) := h.prediction_shift hΩ hb hR (-j) (t.val : K)
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae ((ae_all_iff.mpr hi).mono fun y hy => ?_)
  refine Finset.prod_congr rfl fun t ht' => ?_
  have h₁ := hy ⟨t,ht'⟩
  simpa [sub_eq_add_neg] using h₁.symm

end SarnakK.OrdinaryLaw
