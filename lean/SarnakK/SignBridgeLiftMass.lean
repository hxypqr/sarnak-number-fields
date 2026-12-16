module

public import SarnakK.SignBridgeLiftRegion

/-!
# The missing mass of the normalized kernel equals the normalized count of removed edges
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open Overlap RobustSet

variable {α V : Type} {G H : Finset (α × α)} (z : α → V) (S : Finset V)
    {L N : ℝ}

theorem kernel_sum (G : Finset (α × α)) (L N : ℝ) :
    (∑ x : ↥S, ∑ y : ↥S, labelKernel G z S L N x y) =
      L / N^2 * (induced G z S).card := by
  have ht : ∑ x : ↥S, (outgoing G z S x.val).card = (induced G z S).card := by
    rw [Finset.sum_coe_sort S (fun x => (outgoing G z S x).card)]
    simp only [outgoing,Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ induced G z S, 1 := by
        exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2.1]
      _ = _ := by simp
  simp only [labelKernel,labelsOn,← Finset.mul_sum]
  congr 1
  exact_mod_cast (show (∑ x : ↥S, ∑ y : ↥S, edgeCount G z x.val y.val) =
    (induced G z S).card by simp_rw [edgeCount_row]; exact ht)

theorem kernel_diff (h : H ⊆ G) (L N : ℝ) (x y : ↥S) :
    labelKernel G z S L N x y - labelKernel H z S L N x y =
      labelKernel (G \ H) z S L N x y := by
  have hsub : bundle H z x.val y.val ⊆ bundle G z x.val y.val :=
    Finset.filter_subset_filter _ h
  have he : bundle (G \ H) z x.val y.val = bundle G z x.val y.val \ bundle H z x.val y.val := by
    ext a
    simp only [bundle,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  unfold labelKernel labelsOn edgeCount
  rw [he,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),mul_sub]

theorem kernel_mono (h : H ⊆ G) (hL : 0 < L) (N : ℝ) (x y : ↥S) :
    labelKernel H z S L N x y ≤ labelKernel G z S L N x y :=
  sub_nonneg.mp ((kernel_diff z S h L N x y).symm ▸
    labelKernel_nonneg (G \ H) z S hL N x y)

theorem restricted_mono (h : H ⊆ G) (hL : 0 < L) (N : ℝ) (A : Finset ↥S) (x y : ↥S) :
    onSet (labelKernel H z S L N) A x y ≤ onSet (labelKernel G z S L N) A x y := by
  unfold onSet
  split
  · exact kernel_mono z S h hL N x y
  · exact le_rfl

end SarnakK.SimLift
