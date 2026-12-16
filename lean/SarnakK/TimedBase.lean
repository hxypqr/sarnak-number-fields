module

public import SarnakK.TimedDilation

/-!
# The measurable base of the timed law

The visible data consist of time and the full collection of residues.
Filling the sign coordinates with zero gives a measurable section. Both
translation and dilation act on the visible data independently of this
choice of signs, and translation has an inverse on the base.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped NumberField Classical MeasureTheory

variable (K : Type) [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) ×
  (∀ m : ℕ+, Fin (Module.finrank ℚ K) → ZMod (m : ℕ)))

def timedData (x : Y) : D := (x.1, x.2.2)

def timedBase : MeasurableSpace Y :=
  MeasurableSpace.comap (timedData K) inferInstance

theorem measurable_timedData : Measurable (timedData K) := by
  unfold timedData
  exact measurable_fst.prodMk (measurable_snd.comp measurable_snd)

theorem timedData_visible : Measurable[timedBase K] (timedData K) :=
  comap_measurable _

theorem timedBase_le : timedBase K ≤ (inferInstance : MeasurableSpace Y) :=
  (measurable_timedData K).comap_le

private def fillSigns (x : D) : Y :=
  (x.1, (fun _ => ⟨0, by constructor <;> norm_num⟩, x.2))

private theorem measurable_fillSigns : Measurable (fillSigns K) := by
  unfold fillSigns
  exact measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

variable {K}

theorem timedBase_shift (e : Coordinates K) (i : 𝓞 K) :
    (timedBase K).comap (timedShift e i) = timedBase K := by
  letI := timed_borel K
  let T (j : 𝓞 K) := timedData K ∘ timedShift e j ∘ fillSigns K
  have hT (j : 𝓞 K) : Measurable (T j) :=
    (measurable_timedData K).comp
      ((continuous_timedShift e j).measurable.comp (measurable_fillSigns K))
  unfold timedBase
  rw [MeasurableSpace.comap_comp]
  apply le_antisymm
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (T i) (hT i) rfl
  · refine MeasurableSpace.comap_le_comap_of_eq_comp (T (-i)) (hT (-i)) ?_
    funext x
    change (x.1, x.2.2) = (x.1, (shiftState e (-i) (shiftState e i x.2)).2)
    rw [← shiftState_add, neg_add_cancel, shiftState_zero]

theorem timedBase_dilate_le (e : Coordinates K) (a : 𝓞 K) :
    (timedBase K).comap (timedDilate e a) ≤ timedBase K := by
  letI := timed_borel K
  let T := timedData K ∘ timedDilate e a ∘ fillSigns K
  have hT : Measurable T :=
    (measurable_timedData K).comp
      ((continuous_timedDilate e a).measurable.comp (measurable_fillSigns K))
  unfold timedBase
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp T hT rfl

theorem timedSlice_visible (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) :
    MeasurableSet[timedBase K] (timedSlice e a ha) := by
  have h : MeasurableSet (fillSigns K ⁻¹' timedSlice e a ha) :=
    (measurable_fillSigns K) (timedSlice_measurable e a ha)
  exact (timedData_visible K) h

end SarnakK.OrdinaryLaw
