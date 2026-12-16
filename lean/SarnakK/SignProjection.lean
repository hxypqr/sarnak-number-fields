module

public import SarnakK.ConditionalTest
public import SarnakK.PinnedMarks
public import SarnakK.PredictionField
public import SarnakK.RowPrediction

/-!
# Conditional projection of a finite test with residue coefficients

The coefficients may inspect the full common period and need no
bound uniform in the period. For the pull-out property, boundedness
of each individual coefficient on that finite set suffices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable (e : Coordinates K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (ν : Measure (TimedOrbit K))

theorem ideal_visible (g : (𝓞 K ⧸ I) → ℂ) :
    Measurable[predictionField ν] (fun y : Y => g (readIdeal e I hI y.2)) := by
  let m := idealModulus I hI
  let f (v : Fin (Module.finrank ℚ K) → ZMod (m : ℕ)) :=
    g (Ideal.Quotient.mk I (residueLift e m v))
  have hf : Measurable f := measurable_of_countable _
  have hv := (measurable_pi_apply m).comp (timedData_visible K).snd
  exact (hf.comp hv).mono (predictionField_base ν) le_rfl

variable [IsFiniteMeasure ν] [Fintype (𝓞 K ⧸ I)]

theorem sign_coefficient_integrable (i : 𝓞 K) (g : (𝓞 K ⧸ I) → ℂ) :
    Integrable (timedSign (i : K) • fun y : Y => g (readIdeal e I hI y.2)) ν := by
  have h := (ideal_visible e I hI ν g).mono (predictionField_le ν) le_rfl
  refine (integrable_const (μ := ν) (∑ z, ‖g z‖)).mono'
    ((timedSign_measurable (i : K)).smul h).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖timedSign (i : K) y • g (readIdeal e I hI y.2)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (abs_readSign_le (i : K) y.2)).trans ?_
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

theorem FieldExterior.project_residue (h : FieldExterior ν) (C : Finset (𝓞 K))
    (g : 𝓞 K → (𝓞 K ⧸ I) → ℂ) {H : Y → ℝ} (hH : Integrable H ν)
    (hb : ∀ᵐ y ∂ν, ‖∑ i ∈ C, timedSign (i : K) y • g i (readIdeal e I hI y.2)‖ ≤ H y) :
    ∀ᵐ y ∂ν, ‖∑ i ∈ C, clipped ν i y • g i (readIdeal e I hI y.2)‖ ≤
      ν[H | predictionField ν] y := by
  refine project_envelope C (fun i => timedSign (i : K)) (clipped ν)
    (fun i y => g i (readIdeal e I hI y.2)) (fun i _ => timedSign_integrable ν _)
    (fun i _ => (clipped_ae ν i).trans (h.conditional_means (i : K)))
    (fun i _ => (ideal_visible e I hI ν (g i)).aestronglyMeasurable)
    (fun i _ => sign_coefficient_integrable e I hI ν i (g i)) hH hb

end SarnakK.OrdinaryLaw
