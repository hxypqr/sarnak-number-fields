module

public import SarnakK.CornerSubstitution

/-!
# Deriving both lattice laws from an integral graded model
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

open PrimeTransfer
variable {p : Presentation} {M : Realization p}

theorem prefix_fixed {r : ℕ} (A : Chart r) (x : Space r) (z : Fin r → ℤ)
    (i : Fin r) {k l : ℕ} (hi : i.val < k) (h : k ≤ l) :
    prefixAction A x z l i = prefixAction A x z k i := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [prefixAction]
    split
    · rename_i hmr
      unfold Chart.shift
      rw [A.earlier _ i (show i.val < m from hi.trans_le hm)]
      exact ih
    exact ih

theorem prefix_diagonal {r : ℕ} (A : Chart r) (x : Space r) (z : Fin r → ℤ)
    (i : Fin r) :
    latticeAction A x z i = prefixAction A x z i.val i + (z i:ℝ) := by
  unfold latticeAction
  rw [prefix_fixed A x z i (Nat.lt_succ_self _) i.isLt,prefixAction,dite_eq_left i.isLt]
  exact A.diagonal _ _ _

theorem displacement_increment (h : IntegralModel M) (i : Fin p.dim)
    (x y t : Space p.dim) (he : ∀ j, j < i → x j = y j) :
    p.chart.displacement x t i - x i = p.chart.displacement y t i - y i := by
  obtain ⟨x,rfl⟩ := M.law.coord.surjective x
  obtain ⟨y,rfl⟩ := M.law.coord.surjective y
  obtain ⟨t,rfl⟩ := M.law.coord.surjective t
  rw [h.exactAction.diff,h.exactAction.diff]
  exact right_increment h i x y _ he

theorem laws_of_integral (h : IntegralModel M) : LatticeLaw p.chart := by
  refine ⟨lattice_quotient h,?_⟩
  intro i
  obtain ⟨P,hP⟩ := prefix_gap_formula p.chart i
  refine ⟨P,?_⟩
  intro x y z
  have ht := displacement_increment h i (latticeAction p.chart x z)
    (prefixAction p.chart x z i.val) y
    (fun j hj => prefix_fixed p.chart x z j (show j.val < i.val from hj) i.isLt.le)
  rw [prefix_diagonal] at ht
  rw [← hP]
  linarith

end SarnakK.Malcev
