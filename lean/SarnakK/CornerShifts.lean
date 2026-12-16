module

public import SarnakK.CornerBits
public import SarnakK.HeckeBridgeChart

/-!
# The ordered right lattice action in Mal'cev coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {r d : ℕ} {A : Chart r}

def prefixAction (A : Chart r) (x : Space r) (z : Fin r → ℤ) : ℕ → Space r
  | 0 => x
  | j+1 => if h : j < r then
      A.shift ⟨j,h⟩ (prefixAction A x z j) (z ⟨j,h⟩)
    else prefixAction A x z j

def latticeAction (A : Chart r) (x : Space r) (z : Fin r → ℤ) := prefixAction A x z r

theorem prefixAction_eq (x : Space r) {a b : Fin r → ℤ} {k : ℕ}
    (h : ∀ i : Fin r, i.val < k → a i = b i) :
    prefixAction A x a k = prefixAction A x b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [prefixAction,prefixAction,he]
    split
    · rename_i hk
      rw [h ⟨k,hk⟩ (Nat.lt_succ_self k)]
    · rfl

theorem latticeAction_preserves {F : Space r → ℂ} {L : ℝ} (hf : A.Observable L F)
    (x : Space r) (z : Fin r → ℤ) : F (latticeAction A x z) = F x := by
  suffices ∀ k, F (prefixAction A x z k) = F x from this r
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixAction]
    split
    · exact (hf.period _ _ _).trans ih
    · exact ih

theorem latticeAction_reduce (A : Chart r) (x : Space r) :
    ∃ z, ‖latticeAction A x z‖ ≤ 1 := by
  have hm : ∀ k ≤ r, ∃ z, ∀ i : Fin r, i.val < k →
      0 ≤ prefixAction A x z k i ∧ prefixAction A x z k i < 1 := by
    intro k hk
    induction k with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      let j : Fin r := ⟨k,hk⟩
      let m : ℤ := -⌊prefixAction A x z k j⌋
      let w := Function.update z j m
      have h : prefixAction A x w k = prefixAction A x z k := by
        apply prefixAction_eq
        intro i hi
        exact Function.update_of_ne (show i ≠ j from ne_of_lt (show i < j from hi)) _ _
      refine ⟨w,?_⟩
      intro i hi
      rw [prefixAction,dite_eq_left (show k < r from hk),h]
      change 0 ≤ A.shift j (prefixAction A x z k) (w j) i ∧
        A.shift j (prefixAction A x z k) (w j) i < 1
      unfold Chart.shift
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|he
      · rw [A.earlier j i hlt]
        exact hz i hlt
      rw [show i = j from Fin.ext he,A.diagonal,show w j = m from Function.update_self ..]
      unfold m
      rw [Int.cast_neg,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  obtain ⟨z,hz⟩ := hm r le_rfl
  refine ⟨z,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
  intro i
  obtain ⟨h,h'⟩ := hz i i.isLt
  unfold latticeAction
  rw [Real.norm_eq_abs,abs_of_nonneg h]
  exact h'.le

abbrev Earlier (i : Fin r) := {j : Fin r // j < i}
abbrev ShiftVars (i : Fin r) := (Fin r ⊕ Fin r) ⊕ Earlier i

def shiftVars (i : Fin r) (x y : Space r) (z : Fin r → ℤ) : ShiftVars i → ℝ :=
  Sum.elim (Sum.elim x y) (fun j => (z j.val:ℝ))

/-- Right invariance under the lattice, and the triangular polynomial
formula for the coordinates of x γ y⁻¹. -/
structure LatticeLaw (A : Chart r) : Prop where
  quotient : ∀ a b : Fin r → ℤ, ∃ c : Fin r → ℤ, ∀ x y,
    A.displacement (latticeAction A x a) (latticeAction A y b) =
      A.displacement (latticeAction A x c) y
  triangular : ∀ i : Fin r, ∃ p : MvPolynomial (ShiftVars i) ℝ,
    ∀ x y : Space r, ∀ z : Fin r → ℤ, A.displacement (latticeAction A x z) y i =
      (z i:ℝ) + MvPolynomial.eval (shiftVars i x y z) p

end SarnakK.Malcev
