module

public import Mathlib

/-!
# Sampling a complete section of a finite residue map

A sample assigns a point of the original probability space to each
residue. It retains that point's joint data at all sites. The choice
is made independently between residues only to construct a coupling.
The original process need not have any independent coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ResidueSection
open MeasureTheory Filter
open scoped BigOperators ENNReal Classical

variable {Z X : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace X]
    (μ : Measure X) (r : X → Z)

def fibre (z : Z) : Measure X :=
  (Fintype.card Z : ℝ≥0∞) • μ.restrict {x | r x = z}

def law : Measure (Z → X) := Measure.pi (fibre μ r)

variable (hm : ∀ z, MeasurableSet {x | r x = z})
    (hu : ∀ z, μ {x | r x = z} = (Fintype.card Z : ℝ≥0∞)⁻¹)

include hu in
theorem fibre_probability (z : Z) : IsProbabilityMeasure (fibre μ r z) := by
  constructor
  rw [fibre, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hu]
  exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

include hu in
theorem probability : IsProbabilityMeasure (law μ r) := by
  let _ : ∀ z, IsProbabilityMeasure (fibre μ r z) := fibre_probability μ r hu
  unfold law
  infer_instance

include hu in
theorem eval_preserving (z : Z) :
    MeasurePreserving (fun y : Z → X => y z) (law μ r) (fibre μ r z) := by
  let _ : ∀ z, IsProbabilityMeasure (fibre μ r z) := fibre_probability μ r hu
  exact measurePreserving_eval (fibre μ r) z

include hm hu in
theorem right_inverse : ∀ᵐ y ∂law μ r, Function.RightInverse y r := by
  have hs (z : Z) : ∀ᵐ y ∂law μ r, r (y z) = z := by
    let f : (Z → X) → X := fun y => y z
    have hp : MeasurePreserving f (law μ r) (fibre μ r z) := eval_preserving μ r hu z
    rw [ae_iff]
    change law μ r (f ⁻¹' {x | r x = z}ᶜ) = 0
    rw [← Measure.map_apply hp.measurable (hm z).compl, hp.map_eq, fibre,
      Measure.smul_apply, Measure.restrict_apply (hm z).compl]
    simp
  exact ae_all_iff.mpr hs

include hm hu in
/-- The test may depend jointly on time, signs and the residue.
The same identity works for real costs and complex correlations. -/
theorem integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f μ) :
    (∫ y, ((Fintype.card Z : ℝ)⁻¹ • ∑ z, f (y z)) ∂law μ r) = ∫ x, f x ∂μ := by
  have hfib (z : Z) : Integrable f (fibre μ r z) :=
    hf.restrict.smul_measure (by finiteness)
  have heval (z : Z) : Integrable (fun y : Z → X => f (y z)) (law μ r) :=
    (eval_preserving μ r hu z).integrable_comp_of_integrable (hfib z)
  have hx (z : Z) :
      (∫ y, f (y z) ∂law μ r) =
      (Fintype.card Z : ℝ) • ∫ x, ({x | r x = z} : Set X).indicator f x ∂μ := by
    have hp := eval_preserving μ r hu z
    rw [← integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable f ((law μ r).map (fun y : Z → X => y z)) by
        rw [hp.map_eq]; exact (hfib z).aestronglyMeasurable)]
    rw [hp.map_eq, fibre, integral_smul_measure, ENNReal.toReal_natCast,
      integral_indicator (hm z)]
  have hpartition (x : X) :
      (∑ z : Z, ({u | r u = z} : Set X).indicator f x) = f x := by
    rw [Finset.sum_eq_single (r x)]
    · exact Set.indicator_of_mem (show x ∈ {u | r u = r x} from rfl) f
    · exact fun z _ hne => Set.indicator_of_notMem
        (show x ∉ {u | r u = z} from Ne.symm hne) f
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [integral_smul, integral_finsetSum _ (fun z _ => heval z)]
  simp only [hx, ← Finset.smul_sum]
  rw [inv_smul_smul₀ (by positivity : (Fintype.card Z : ℝ) ≠ 0),
    ← integral_finsetSum _ (fun z _ => hf.indicator (hm z))]
  simp only [hpartition]

end SarnakK.ResidueSection
