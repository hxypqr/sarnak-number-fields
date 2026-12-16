module

public import SarnakK.SignBridgeLiftMass

/-!
# An adaptive deletion rule independent of the future sequence of graphs
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open Overlap RobustSet

variable {α V : Type} {G H : Finset (α × α)} (z : α → V) (S : Finset V)
    {L N : ℝ}

theorem kernel_loss (h : H ⊆ G) (hL : 0 < L) (hN : 0 < N) (A : Finset ↥S)
    {e : ℝ} (hl : ((G \ H).card:ℝ) ≤ e * L * N^2) :
    externalLoss (1/L) (onSet (labelKernel G z S L N) A)
      (onSet (labelKernel H z S L N) A) ≤ e := by
  have hc : ((induced (G \ H) z S).card:ℝ) ≤ e * L * N^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hl
  calc
    _ ≤ 1/L * ∑ x : ↥S, 1/L * ∑ y : ↥S, labelKernel (G \ H) z S L N x y := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun y _ => ?_
      unfold onSet
      split
      · exact (kernel_diff z S h L N x y).le
      · rw [sub_self]
        exact labelKernel_nonneg _ z S hL N x y
    _ ≤ _ := by
      rw [← Finset.mul_sum,kernel_sum]
      calc
        _ ≤ 1/L * (1/L * (L/N^2 * (e*L*N^2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)) (by positivity)
        _ = e := by field_simp

def removed (G H : Finset (α × α)) (L N t : ℝ) (A : Finset ↥S) :=
  forced (1/L) t (onSet (labelKernel G z S L N) A)
    (onSet (labelKernel H z S L N) A) A

theorem removed_antitone (G : Finset (α × α)) {H' : Finset (α × α)}
    (h : H' ⊆ H) (hL : 0 < L) (N t : ℝ) (A : Finset ↥S) :
    removed z S G H L N t A ⊆ removed z S G H' L N t A :=
  forced_antitone (by positivity) t _ _ _ (onSet_nonneg _
    (labelKernel_nonneg H' z S hL N) A) (restricted_mono z S h hL N A) A

theorem retained_kernel (H : Finset (α × α)) (L N : ℝ) (A R : Finset ↥S) :
    cutAway (onSet (labelKernel H z S L N) A) R =
      onSet (labelKernel H z S L N) (A \ R) := by
  funext x y
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;>
    simp [cutAway,onSet,hx,hy]

end SarnakK.SimLift
