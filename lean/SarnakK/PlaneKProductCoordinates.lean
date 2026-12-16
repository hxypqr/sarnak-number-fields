module

public import SarnakK.RealizeKFiltered
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Merging the filtrations of two rational coordinate groups
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Table.Joint
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r t s D : ℕ} (A : Table r s D) (B : Table t s D)

abbrev Index (r t : ℕ) := Fin r ⊕ Fin t

def wt := Sum.elim A.law.weight B.law.weight

def order : Fin (r+t) ≃ Index r t :=
  (Tuple.sort (wt A B ∘ finSumFinEquiv.symm)).trans finSumFinEquiv.symm

def left (i : Fin r) := (order A B).symm (.inl i)
def right (i : Fin t) := (order A B).symm (.inr i)
def weight := wt A B ∘ order A B

theorem left_inj : Function.Injective (left A B) := (order A B).symm.injective.comp Sum.inl_injective
theorem right_inj : Function.Injective (right A B) := (order A B).symm.injective.comp Sum.inr_injective

theorem wt_left (i : Fin r) : weight A B (left A B i) = A.law.weight i := by
  simp [weight,wt,left]

theorem wt_right (i : Fin t) : weight A B (right A B i) = B.law.weight i := by
  simp [weight,wt,right]

theorem sorted : Monotone (weight A B) := Tuple.monotone_sort (wt A B ∘ finSumFinEquiv.symm)

theorem cases' (i : Fin (r+t)) :
    (∃ j, i = left A B j) ∨ (∃ j, i = right A B j) := by
  rcases h : order A B i with j|j
  · exact Or.inl ⟨j,by rw [left,← h,Equiv.symm_apply_apply]⟩
  exact Or.inr ⟨j,by rw [right,← h,Equiv.symm_apply_apply]⟩

def coord : A.G × B.G ≃ Space (r+t) where
  toFun g := Sum.elim (A.law.coord g.1) (B.law.coord g.2) ∘ order A B
  invFun x := (A.law.coord.symm (x ∘ left A B),B.law.coord.symm (x ∘ right A B))
  left_inv g := by
    apply Prod.ext
    · apply A.law.coord.injective
      funext i
      simp [left]
    apply B.law.coord.injective
    funext i
    simp [right]
  right_inv x := by
    funext i
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp [left]
    simp [right]

theorem coord_left (g : A.G × B.G) (i : Fin r) :
    coord A B g (left A B i) = A.law.coord g.1 i := by simp [coord,left]

theorem coord_right (g : A.G × B.G) (i : Fin t) :
    coord A B g (right A B i) = B.law.coord g.2 i := by simp [coord,right]

theorem zero : coord A B 1 = 0 := by
  funext i
  rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [coord_left,Prod.fst_one,A.zero]; rfl
  rw [coord_right,Prod.snd_one,B.zero]; rfl

theorem integral (g : A.G × B.G) : ChainLaw.IntegralAt (coord A B) g ↔
    ChainLaw.IntegralAt A.law.coord g.1 ∧ ChainLaw.IntegralAt B.law.coord g.2 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [coord_left] using h (left A B i),
      fun i => by simpa only [coord_right] using h (right A B i)⟩
  intro h i
  rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [coord_left]
    exact h.1 j
  rw [coord_right]
  exact h.2 j

theorem closed : ChainLaw.Closed (coord A B) := by
  intro a b ha hb
  rw [integral] at ha hb ⊢
  exact ⟨A.closed _ _ ha.1 hb.1,B.closed _ _ ha.2 hb.2⟩

end SarnakK.Hecke.CoordinateInverse.Table.Joint
