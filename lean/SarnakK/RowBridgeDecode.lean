module

public import SarnakK.RowBridgePartition

/-!
# Decoding one observable from aligned finite blocks
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {μ : Measure (TimedOrbit K)} {V : Type} {m : Ideal (𝓞 K)}

def alignedSite (e : Coordinates K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (E : V ≃ (𝓞 K ⧸ m)) (y : Y) : V :=
  E.symm (readIdeal e m hm y.2 - a)

def alignWord (e : Coordinates K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) (words : Y → V → ℝ) (y : Y) : ℝ :=
  let i := alignedSite e hm a E y
  words (timedShift e (-(v i)) y) i

theorem alignedSite_eq (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (E : V ≃ (𝓞 K ⧸ m)) (y : Y) (i : V) :
    alignedSite e hm a E y = i ↔ readIdeal e m hm y.2 = a + E i := by
  rw [alignedSite,Equiv.symm_apply_eq,sub_eq_iff_eq_add']

theorem alignWord_shift (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (words : Y → V → ℝ) {y : Y} (hy : readIdeal e m hm y.2 = a) (i : V) :
    alignWord e hm a v E words (timedShift e (v i) y) = words y i := by
  have hi : alignedSite e hm a E (timedShift e (v i) y) = i := by
    rw [alignedSite_eq]
    exact (readIdeal_shiftState e m hm (v i) y.2).trans (congrArg₂ (· + ·) hy (hv i))
  have ht : timedShift e (-(v i)) (timedShift e (v i) y) = y := by
    refine Prod.ext rfl ?_
    change shiftState e (-(v i)) (shiftState e (v i) y.2) = y.2
    rw [← shiftState_add,neg_add_cancel,shiftState_zero]
  simp only [alignWord,hi,ht]

theorem alignWord_measurable [Fintype V] (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) {words : Y → V → ℝ}
    (hw : ∀ i, Measurable (fun y => words y i)) :
    Measurable (alignWord e hm a v E words) := by
  let _ := timed_borel K
  have he : alignWord e hm a v E words =
      fun y => ∑ i, if alignedSite e hm a E y = i then words (timedShift e (-(v i)) y) i
        else 0 := by
    funext y
    simp only [Fintype.sum_ite_eq,alignWord]
  rw [he]
  apply Finset.measurable_sum
  intro i _
  have h : MeasurableSet {y : Y | alignedSite e hm a E y = i} := by
    simp only [alignedSite_eq]
    exact measurableSet_timed_residue _ _ _
  exact Measurable.ite h ((hw i).comp (continuous_timedShift e _).measurable) measurable_const

theorem alignWord_bound (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) {words : Y → V → ℝ}
    (hw : ∀ y i, |words y i| ≤ 1) (y : Y) :
    |alignWord e hm a v E words y| ≤ 1 := hw _ _

end SarnakK.OrdinaryLaw
