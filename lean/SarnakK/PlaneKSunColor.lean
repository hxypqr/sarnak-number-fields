module

public import SarnakK.PlaneKSunCode
public import SarnakK.PlaneKBracketCells

/-!
# Pigeonholing one common kernel and its carries
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}
variable {χ : G → Fin d → AddChar G ℂ} {Ω : Form d} {z : G} {t : Tuple G}
  {u : System d} {c : Fin (4*d) → ℤ}

variable {Q : Finset (Tuple G)}

def many (Q : Finset (Tuple G)) (n : ℕ) : Prop :=
  (Fintype.card G)^3 ≤ 2^n * Q.card

omit [AddCommGroup G] in
theorem many.nonempty [Nonempty G] (h : many Q n) : Q.Nonempty :=
  Finset.card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h))

def uniform (χ : G → Fin d → AddChar G ℂ) (z : G) (k : ℕ)
    (u : System d) (c : Fin (4*d) → ℤ) (Q : Finset (Tuple G)) : Prop :=
  ∀ t ∈ Q, compatible χ t k u ∧ carry χ z t u c

theorem uniform_subset (z : G) (hk : ℕ) (χ : G → Fin d → AddChar G ℂ) (h : many Q n) :
    ∃ Q' ⊆ Q, many Q' (n+colorCost d hk) ∧ ∃ u c, uniform χ z hk u c Q' := by
  choose w hw using fun t => choose_code χ z t hk
  have hn : Nonempty (Code d hk) := ⟨w (0,0,0,0)⟩
  obtain ⟨b,Q',hs,hq,hb⟩ := Bracket.large_fiber Q w
  refine ⟨Q',hs,?_,rowPart b,intPart b,fun t ht => ?_⟩
  · unfold many
    rw [pow_add,mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (hq.trans (Nat.mul_le_mul_right _ (code_card d hk))))
  rw [← hb t ht]
  exact hw t

theorem uniform.diff (h : uniform χ z k u c Q) {s t : Tuple G} (hs : s ∈ Q) (ht : t ∈ Q) :
    let p := fun x => logs (χ x) z
    kernel u (p s.1-p t.1) (p s.2.1-p t.2.1)
      (p s.2.2.1-p t.2.2.1) (p s.2.2.2-p t.2.2.2) := by
  intro p i
  change linearRow (u i) (image p s - image p t) = 0
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr (((h _ hs).2 i).trans ((h _ ht).2 i).symm))

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
