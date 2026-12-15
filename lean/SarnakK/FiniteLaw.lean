module

public import Mathlib

/-!
# Uniform finite laws for the residue argument

Give each finite residue space its normalized counting measure. This
specializes an integral estimate to a family of finite expectations,
even when the residue space changes with the scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

theorem exists_uniform_law (Z : Type) [Fintype Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧
      (∀ f : Z → ℝ, Integrable f μ ∧ (∫ z, f z ∂μ) = 𝔼 z, f z) ∧
      ∀ f : Z → ℂ, Integrable f μ := by
  let μ := ((Measure.count : Measure Z) Set.univ)⁻¹ • (Measure.count : Measure Z)
  haveI hp : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine ⟨μ, hp, fun f => ⟨Integrable.of_finite, ?_⟩, fun _ => Integrable.of_finite⟩
  have hcard : (Measure.count : Measure Z) Set.univ = (Fintype.card Z : ℝ≥0∞) := by
    simpa only [Finset.coe_univ, Finset.card_univ] using
      Measure.count_apply_finset (Finset.univ : Finset Z)
  unfold μ
  rw [integral_smul_measure, integral_count, hcard, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
    mul_comm]

theorem finite_averaging_limit {α : Type} {l : Filter α} {Z : α → Type}
    [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)]
    (U : ∀ n, Z n → ℝ) (V : ∀ n, Z n → ℂ)
    (hu : Tendsto (fun n => 𝔼 z, U n z) l (𝓝 0))
    (h : ∀ [∀ n, MeasurableSpace (Z n)] (μ : ∀ n, Measure (Z n))
      [∀ n, IsProbabilityMeasure (μ n)],
      (∀ᶠ n in l, Integrable (V n) (μ n)) →
      (∀ᶠ n in l, Integrable (U n) (μ n)) →
      Tendsto (fun n => ∫ z, U n z ∂μ n) l (𝓝 0) →
      Tendsto (fun n => ∫ z, ‖V n z‖ ∂μ n) l (𝓝 0)) :
    Tendsto (fun n => 𝔼 z, ‖V n z‖) l (𝓝 0) := by
  letI : ∀ n, MeasurableSpace (Z n) := fun _ => ⊤
  letI : ∀ n, MeasurableSingletonClass (Z n) :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  choose μ hp hr hc using fun n => exists_uniform_law (Z n)
  letI : ∀ n, IsProbabilityMeasure (μ n) := hp
  have hi : Tendsto (fun n => ∫ z, U n z ∂μ n) l (𝓝 0) :=
    hu.congr' (Eventually.of_forall fun n => (hr n (U n)).2.symm)
  have ht := h μ (Eventually.of_forall fun n => hc n (V n))
    (Eventually.of_forall fun n => (hr n (U n)).1) hi
  exact ht.congr' (Eventually.of_forall fun n => (hr n (fun z => ‖V n z‖)).2)

end SarnakK
