module

public import SarnakK.RealizeKFiltered
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Injective coordinate changes preserve height and weighted degrees
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Table.Joint
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r t s D : ℕ} (A : Table r s D) (B : Table t s D)

variable {I J : Type} {e : I → J} {w : I → ℕ} {v : J → ℕ} {d : ℕ}
  {p : MvPolynomial I ℚ}

theorem rename_height (he : Function.Injective e) (hp : HeightAt D p) :
    HeightAt D (rename e p) := by
  intro a
  by_cases h : (rename e p).coeff a = 0
  · have hd := (p.coeff 0).den_pos.trans_le (hp 0).2
    simpa only [h,Rat.num_zero,Rat.den_zero,Int.natAbs_zero,Nat.zero_le,true_and] using
      (show 1 ≤ D from hd)
  obtain ⟨b,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
  rw [coeff_rename_mapDomain e he]
  exact hp b

theorem rename_degree (he : Function.Injective e) (hw : ∀ i, v (e i) = w i)
    (hp : weightedTotalDegree w p ≤ d) : weightedTotalDegree v (rename e p) ≤ d := by
  rw [weightedTotalDegree_rename_of_injective he,show v ∘ e = w from funext hw]
  exact hp

def duplicate (e : I → J) : I ⊕ I → J ⊕ J := Sum.map e e

theorem dup_inj (he : Function.Injective e) : Function.Injective (duplicate e) := by
  rintro (x|x) (y|y) h <;> simp [duplicate,he.eq_iff] at h ⊢ <;> exact h

theorem dup_comp {X : Type} {x y : J → X} {u t : I → X} (hx : ∀ i, x (e i) = u i)
    (hy : ∀ i, y (e i) = t i) : Sum.elim x y ∘ duplicate e = Sum.elim u t := by
  funext i
  rcases i with i|i
  · exact hx i
  exact hy i

theorem dup_degree {q : MvPolynomial (I ⊕ I) ℚ}
    (he : Function.Injective e) (hw : ∀ i, v (e i) = w i)
    (hp : weightedTotalDegree (Sum.elim w w) q ≤ d) :
    weightedTotalDegree (Sum.elim v v) (rename (duplicate e) q) ≤ d :=
  rename_degree (dup_inj he) (congrFun (dup_comp hw hw)) hp

end SarnakK.Hecke.CoordinateInverse.Table.Joint
