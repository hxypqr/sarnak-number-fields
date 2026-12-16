module

public import SarnakK.Field
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Int.Interval

/-!
# Integral horizontal approximants on real windows

An integer polynomial taking values in a small finite set on a sufficiently large
integer grid must be constant. Applying grid interpolation to the product of
its differences from those values avoids choosing a leading monomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open MvPolynomial

variable {ι : Type*}

/-- The denominator and the error are recorded after clearing denominators. -/
def Relation (r : ℕ) (f : (ι → ℝ) → ℝ) (W : Set (ι → ℝ)) (d : ℕ) (B : ℝ) : Prop :=
  ∃ p : MvPolynomial ι ℤ, p.totalDegree ≤ r ∧
    ∀ x ∈ W, |d * f x - eval₂Hom (Int.castRingHom ℝ) x p| ≤ B

theorem grid_constant [Finite ι] {r : ℕ} {p : MvPolynomial ι ℤ}
    {S : ι → Finset ℤ} {Y : Finset ℤ} (hp : p.totalDegree ≤ r)
    (hs : ∀ i, Y.card * r < (S i).card)
    (hv : ∀ x : ι → ℤ, (∀ i, x i ∈ S i) → eval x p ∈ Y) :
    ∃ c : ℤ, p = C c := by
  let g (y : ℤ) := p - C y
  have hd : (∏ y ∈ Y, g y).totalDegree ≤ Y.card * r := by
    refine (totalDegree_finsetProd Y g).trans ?_
    simpa using (Finset.sum_le_sum (s := Y) (f := fun y => (g y).totalDegree)
      (g := fun _ => r) fun y _ => (totalDegree_sub_C_le p y).trans hp)
  have hz : (∏ y ∈ Y, g y) = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · exact fun i => (degreeOf_le_totalDegree _ i).trans_lt (hd.trans_lt (hs i))
    · intro x hx
      rw [map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨eval x p,hv x hx,by simp [g]⟩
  obtain ⟨c,_,hc⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨c,sub_eq_zero.mp hc⟩

theorem cast_eval (p : MvPolynomial ι ℤ) (x : ι → ℤ) :
    eval₂Hom (Int.castRingHom ℝ) (fun i => (x i : ℝ)) p = (eval x p : ℝ) :=
  (eval₂_comp (Int.castRingHom ℝ) x p).symm

theorem ext_real {p q : MvPolynomial ι ℤ}
    (he : ∀ x : ι → ℝ, eval₂Hom (Int.castRingHom ℝ) x p =
      eval₂Hom (Int.castRingHom ℝ) x q) : p = q := by
  apply MvPolynomial.funext
  intro x
  have h := he (fun i => (x i : ℝ))
  rw [cast_eval,cast_eval] at h
  exact Int.cast_injective h

end SarnakK.Horizontal
