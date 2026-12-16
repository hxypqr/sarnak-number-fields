module

public import SarnakK.LawEntropyChoice
public import SarnakK.RowBridgeSlots

/-!
# Averaging the composite first-hit marks over suffix tuples

Both composite marks use the same product of cell probabilities.
Their variance bounds follow from the two flags in the slot estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open CellLaw
open scoped Classical BigOperators NumberField

variable {S : Type} [Fintype S] [DecidableEq S] {J : S → Type} [∀ s, Fintype (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {Q : Labels J I → Type} [∀ l, Fintype (Q l)]

theorem newMark_all (x : ∀ s, J s → ℝ)
    (r : ∀ l, Q l) (z : ∀ l, Q l) :
    newMark (Q := Q) (fun _ => false) x (fun s j i => r ⟨s,⟨j,i⟩⟩) z =
    ∑ j, tupleWeight I x j * allMark (fun l => r (chooseLabel j l))
      (fun l => z (chooseLabel j l)) := by
  unfold newMark slot
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib,tupleWeight,allMark]
  exact congrArg (_ * ·) (expect_prod_coords (Z := fun s => I s (j s))
    (fun s i => hit (fun a => r ⟨s,⟨j s,a⟩⟩) i (z ⟨s,⟨j s,i⟩⟩))).symm

theorem newMark_rest (x : ∀ s, J s → ℝ)
    (r : ∀ l, Q l) (z : ∀ l, Q l) :
    newMark (Q := Q) (fun _ => true) x (fun s j i => r ⟨s,⟨j,i⟩⟩) z =
    ∑ j, tupleWeight I x j * 𝔼 d, restMark (fun l => r (chooseLabel j l)) d
      (fun l => z (chooseLabel j l)) :=
  newMark_expansion (Q := Q) x (fun s j i => r ⟨s,⟨j,i⟩⟩) z

end SarnakK.OrdinaryLaw
