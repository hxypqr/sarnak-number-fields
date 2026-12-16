module

public import SarnakK.CornerShifts
public import SarnakK.CornerFill

/-!
# The partial lattice matching invariant
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {r d : ℕ} {A : Chart r}


def gap (A : Chart r) (x y : Space r) (z : Fin r → ℤ) : Space r :=
  A.displacement (latticeAction A x z) y

theorem shiftVars_congr (i : Fin r) (x y : Space r) {z w : Fin r → ℤ}
    (h : ∀ j, j < i → z j = w j) :
    shiftVars i x y z = shiftVars i x y w := by
  funext j
  rcases j with _|j
  · rfl
  simp [shiftVars,h _ j.property]

theorem LatticeLaw.gap_congr (ha : LatticeLaw A)
    (i : Fin r) (x y : Space r) {z w : Fin r → ℤ}
    (h : ∀ j, j ≤ i → z j = w j) :
    gap A x y z i = gap A x y w i := by
  obtain ⟨p,hp⟩ := ha.triangular i
  unfold gap
  rw [hp,hp,h i le_rfl,shiftVars_congr i x y (fun j hj => h j hj.le)]

variable {n k : ℕ} {X Y : Bits n → Space r} {ε : ℝ}
    {z w : Bits n → Fin r → ℤ}

def Tracked (A : Chart r) (X Y : Bits n → Space r) (z : Bits n → Fin r → ℤ)
    (ε : ℝ) (k j : ℕ) : Prop :=
  ∀ i : Fin r, i.val < j → BitOrder k (fun b => (z b i:ℝ)) ∧
    |gap A (X (bottomBit n)) (Y (bottomBit n)) (z (bottomBit n)) i| ≤ 3^n * ε

theorem next_matching (ha : LatticeLaw A)
    {i : Fin r} {l : ℕ} {p : MvPolynomial (ShiftVars i) ℝ}
    (hp : ∀ x y z, gap A x y z i = (z i:ℝ) + MvPolynomial.eval (shiftVars i x y z) p)
    (he : BitOrder l (fun b => MvPolynomial.eval (shiftVars i (X b) (Y b) (w b)) p))
    (hl : l ≤ n) (hε : 0 ≤ ε) (hs : (6:ℝ)^n*ε < 1)
    (hz : ∀ b, b ≠ bottomBit n → ∀ j, |gap A (X b) (Y b) (z b) j| ≤ ε)
    (hw : ∀ b, b ≠ bottomBit n → w b = z b)
    (hm : Tracked A X Y w ε k i.val) :
    ∃ u, (∀ b, b ≠ bottomBit n → u b = z b) ∧ Tracked A X Y u ε (max k l) (i.val+1) := by
  obtain ⟨v,hv,hv',hv₀⟩ := he.fill hl hε hs (z := fun b => z b i) (by
    intro b hb
    rw [hw b hb,← hp]
    exact hz b hb i)
  let u (b : Bits n) := Function.update (w b) i (v b)
  have hu (b) (j) (hj : j < i) : u b j = w b j := Function.update_of_ne hj.ne _ _
  refine ⟨u,?_,?_⟩
  · intro b hb
    unfold u
    rw [hw b hb,hv' b hb,Function.update_eq_self]
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|hij
  · obtain ⟨hord,hgap⟩ := hm j hlt
    have hj' : j < i := hlt
    refine ⟨?_,?_⟩
    · simp only [hu _ j hj']
      exact hord.raise (le_max_left _ _)
    · rw [ha.gap_congr j _ _ (fun a ha' => hu _ a (lt_of_le_of_lt ha' hj'))]
      exact hgap
  rw [show j = i from Fin.ext hij]
  have hi (b) : u b i = v b := Function.update_self ..
  refine ⟨?_,?_⟩
  · simp only [hi]
    exact hv.raise (le_max_right _ _)
  rw [hp,hi,shiftVars_congr i _ _ (hu _)]
  exact hv₀

end SarnakK.Malcev
