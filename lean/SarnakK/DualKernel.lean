module

public import SarnakK.BoxEmbedding

/-! # The cube with its origin removed -/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def dualCube (s : ℕ) (g : G → ℝ) (x : G) : ℝ :=
  𝔼 h : Fin s → G, ∏ ω ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    g (x + ∑ i ∈ ω, h i)

theorem dualCube_bound (s : ℕ) (g : G → ℝ) (hg : ∀ x, |g x| ≤ 1) (x : G) :
    |dualCube s g x| ≤ 1 := by
  unfold dualCube
  refine le_trans (b := 𝔼 h : Fin s → G, |∏ ω ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    g (x + ∑ i ∈ ω, h i)|) ?_ ?_
  · rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Fin s → G)) : (0:ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  refine Finset.expect_le Finset.univ_nonempty fun h _ => ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _)

theorem dualCube_translate (s : ℕ) (g : G → ℝ) (x t : G) :
    dualCube s g (t + x) = dualCube s (fun y => g (t + y)) x := by
  simp only [dualCube, add_assoc]

end SarnakK
