module

public import SarnakK.PredictionLaw

/-!
# Moving the visible data between two dilations

Undo the first multiplier on time and residues and apply the second.
The recovery assertion holds almost everywhere on the sampled law.
The divisibility mark reads only the residue part of the visible data.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)

def moveBase (e : Coordinates K) (p q : 𝓞 K) : D → D :=
  if hp : p ≠ 0 then
    fun y => (timeMul e q ((timeMulEquiv e hp).symm y.1),
      fun m => mulResidue e q m (undoResidue e hp y.2 m))
  else id

theorem continuous_moveBase (e : Coordinates K) (p q : 𝓞 K) :
    Continuous (moveBase e p q) := by
  by_cases hp : p ≠ 0
  · rw [moveBase, dite_eq_left hp]
    refine Continuous.prodMk ?_ (continuous_pi fun m => ?_)
    · exact (timeMul e q).continuous.comp
        ((timeMulEquiv e hp).symm.continuous.comp continuous_fst)
    · have hc : Continuous (mulResidue e q m) := continuous_of_discreteTopology
      exact hc.comp ((continuous_apply m).comp ((continuous_undoResidue e hp).comp continuous_snd))
  · rw [moveBase, dite_eq_right hp]
    exact continuous_id

theorem measurable_moveBase (e : Coordinates K) (p q : 𝓞 K) :
    Measurable (moveBase e p q) := by
  letI : Countable ℕ+ := PNat.coe_injective.countable
  exact (continuous_moveBase e p q).measurable

theorem TimedSamples.moveBase_dilate {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R l μ) {p : 𝓞 K} (hp : p ≠ 0) (q : 𝓞 K) :
    ∀ᵐ z ∂μ, moveBase e p q (timedData K (timedDilate e p z)) =
      timedData K (timedDilate e q z) := by
  have hu := h.forget.undo hp
  have hv := ae_of_ae_map (μ := μ) measurable_snd.aemeasurable hu
  refine hv.mono fun z hz => ?_
  rw [moveBase, dite_eq_left hp]
  exact Prod.ext (congrArg (timeMul e q) ((timeMulEquiv e hp).symm_apply_apply z.1))
    (congrArg (fun t : ResidueTower K => fun m => mulResidue e q m (t m)) hz)

def markBase (e : Coordinates K) (a : 𝓞 K) : D → ℝ :=
  if ha : a ≠ 0 then
    fun y => dividesState e a ha ((fun _ => ⟨0, by constructor <;> norm_num⟩), y.2)
  else fun _ => 0

theorem continuous_markBase (e : Coordinates K) (a : 𝓞 K) :
    Continuous (markBase e a) := by
  by_cases ha : a ≠ 0
  · rw [markBase, dite_eq_left ha]
    let f : K → Set.Icc (-1 : ℝ) 1 := fun _ => ⟨0, by constructor <;> norm_num⟩
    have hf : Continuous (fun y : D => (f, y.2)) := continuous_const.prodMk continuous_snd
    exact (continuous_dividesState e a ha).comp hf
  · rw [markBase, dite_eq_right ha]
    exact continuous_const

theorem measurable_markBase (e : Coordinates K) (a : 𝓞 K) :
    Measurable (markBase e a) := by
  letI : Countable ℕ+ := PNat.coe_injective.countable
  exact (continuous_markBase e a).measurable

theorem markBase_timedData (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) (x : TimedOrbit K) :
    markBase e a (timedData K x) = dividesState e a ha x.2 := by
  rw [markBase, dite_eq_left ha] <;> rfl

theorem markBase_zero_or_one (e : Coordinates K) (a : 𝓞 K) (y : D) :
    markBase e a y = 0 ∨ markBase e a y = 1 := by
  by_cases ha : a ≠ 0
  · rw [markBase, dite_eq_left ha]
    simp only [dividesState]
    split <;> simp
  · rw [markBase, dite_eq_right ha]
    exact Or.inl rfl

theorem markBase_nonneg (e : Coordinates K) (a : 𝓞 K) (y : D) : 0 ≤ markBase e a y := by
  rcases markBase_zero_or_one e a y with h|h <;> rw [h] <;> norm_num

theorem markBase_le_one (e : Coordinates K) (a : 𝓞 K) (y : D) : markBase e a y ≤ 1 := by
  rcases markBase_zero_or_one e a y with h|h <;> rw [h] <;> norm_num

end SarnakK.OrdinaryLaw
