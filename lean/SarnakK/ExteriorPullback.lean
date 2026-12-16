module

public import SarnakK.WindowConstruction

/-!
# Replacing a base observation almost everywhere

On the set where the two observations coincide, the enlarged exterior
field has the same trace as the smaller one. This gives representatives
of its measurable sets up to null sets, without any completeness
requirement on the underlying measure or on the two fields.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorWindow
open MeasureTheory Filter

theorem omitting_condExp_eq {X K Y : Type} [m : MeasurableSpace X] [mY : MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {b : X → Y} {B : MeasurableSpace X}
    {U : K → X → ℝ} (hb : Measurable[m] b) (hU : ∀ r, Measurable[m] (U r))
    (hle : B ≤ MeasurableSpace.comap b inferInstance) {p : X → Y}
    (hp : Measurable[B] p) (he : b =ᵐ[μ] p) (i : K) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | omitting B U i] =ᵐ[μ] μ[f | omitting (MeasurableSpace.comap b inferInstance) U i] := by
  let C := MeasurableSpace.comap b mY
  let _ : MeasurableSpace X := m
  have hsmall : omitting B U i ≤ m := omitting_le (mX := m) (hle.trans hb.comap_le) hU i
  have hlarge : omitting C U i ≤ m := omitting_le (mX := m) hb.comap_le hU i
  have hinc : omitting B U i ≤ omitting C U i :=
    sup_le (hle.trans le_sup_left) le_sup_right
  let Z := {x : X // b x = p x}
  let ι : Z → X := fun x => x.val
  have hbase : C.comap ι ≤ B.comap ι := by
    have heq : b ∘ ι = p ∘ ι := funext fun x => x.property
    unfold C
    rw [MeasurableSpace.comap_comp, heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hp.comap_le
  have htrace : (omitting C U i).comap ι ≤ (omitting B U i).comap ι := by
    unfold omitting
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_sup]
    exact sup_le (hbase.trans le_sup_left) le_sup_right
  refine ae_eq_condExp_of_forall_setIntegral_eq hlarge hf
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ ?_
  · intro s hs _
    have hs' : MeasurableSet[(omitting C U i).comap ι] (ι ⁻¹' s) := ⟨s, hs, rfl⟩
    obtain ⟨t, ht, ht'⟩ := htrace _ hs'
    have hst : s =ᵐ[μ] t := by
      filter_upwards [he] with x hx
      exact congrArg (fun E : Set Z => (⟨x, hx⟩ : Z) ∈ E) ht'.symm
    rw [Measure.restrict_congr_set hst]
    exact setIntegral_condExp hsmall hf ht
  · have hm : StronglyMeasurable[omitting B U i] (μ[f | omitting B U i]) :=
      stronglyMeasurable_condExp
    exact (hm.mono hinc).aestronglyMeasurable

end SarnakK.ExteriorWindow
