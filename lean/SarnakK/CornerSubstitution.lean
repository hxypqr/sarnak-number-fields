module

public import SarnakK.CornerWeights

/-!
# Polynomial dependence on the earlier shift parameters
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

open MvPolynomial

theorem eval_after {I J : Type} (x : J → ℝ) (q : I → MvPolynomial J ℝ)
    (P : MvPolynomial I ℝ) :
    eval x (bind₁ q P) = eval (fun i => eval x (q i)) P :=
  eval₂Hom_bind₁ (RingHom.id ℝ) x q P

theorem prefix_formula {r : ℕ} (A : Chart r) (i : Fin r) (k : ℕ) (hk : k ≤ i.val) :
    ∃ P : Fin r → MvPolynomial (ShiftVars i) ℝ, ∀ x y z,
      prefixAction A x z k = coords P (shiftVars i x y z) := by
  induction k with
  | zero =>
    refine ⟨fun j => X (.inl (.inl j)),?_⟩
    intro x y z
    funext j
    simp [prefixAction,coords,shiftVars]
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih (by omega)
    have hl : k < r := by omega
    let j : Fin r := ⟨k,hl⟩
    let a : Earlier i := ⟨j,hk⟩
    let q : Option (Fin r) → MvPolynomial (ShiftVars i) ℝ :=
      fun t => Option.elim t (X (.inr a)) P
    refine ⟨fun l => bind₁ q (A.right j l),?_⟩
    intro x y z
    have he : (fun t => eval (shiftVars i x y z) (q t)) =
        withParameter (prefixAction A x z k) (z j) := by
      funext t
      cases t with
      | none =>
        change eval _ (X _) = (z j:ℝ)
        rw [eval_X]
        rfl
      | some l =>
        rw [hP x y z]
        rfl
    rw [prefixAction,dite_eq_left hl]
    funext l
    change eval (withParameter (prefixAction A x z k) (z j)) (A.right j l) =
      eval _ (bind₁ q (A.right j l))
    rw [eval_after,he]

theorem prefix_gap_formula {r : ℕ} (A : Chart r) (i : Fin r) :
    ∃ P : MvPolynomial (ShiftVars i) ℝ, ∀ x y z,
      A.displacement (prefixAction A x z i.val) y i =
        eval (shiftVars i x y z) P := by
  obtain ⟨P,hP⟩ := prefix_formula A i i.val le_rfl
  let q : Fin r ⊕ Fin r → MvPolynomial (ShiftVars i) ℝ :=
    Sum.elim P fun j => X (.inl (.inr j))
  refine ⟨bind₁ q (A.difference i),?_⟩
  intro x y z
  have he : (fun t => eval (shiftVars i x y z) (q t)) =
      Sum.elim (prefixAction A x z i.val) y := by
    rw [hP x y z]
    funext t
    cases t with
    | inl a => rfl
    | inr a =>
      change eval _ (X _) = y a
      rw [eval_X]
      rfl
  rw [eval_after,he]
  rfl

end SarnakK.Malcev
