module

public import SarnakK.RealizeKFiltered

/-!
# Explicit degree-one torus tables

The Mal'cev law is addition, the lattice consists of integer vectors,
and a linear progression has trivial second and higher differences.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

namespace Torus

variable {I : Type} {r s D : ℕ}

abbrev GroupAt (r : ℕ) := Multiplicative (Space r)

theorem weighted_one (P : MvPolynomial I ℚ) (h : P.totalDegree ≤ 1)
    {w : I → ℕ} (hw : ∀ i, w i = 1) : weightedTotalDegree w P ≤ 1 := by
  apply Finset.sup_le
  intro m hm
  simp only [Finsupp.weight_apply,Finsupp.sum,hw,smul_eq_mul,mul_one]
  exact (le_totalDegree hm).trans h

def law (r : ℕ) : GradedGroup (GroupAt r) r where
  coord := Multiplicative.toAdd
  weight _ := 1
  positive _ := Nat.one_pos
  mulPoly i := X (Sum.inl i) + X (Sum.inr i)
  invPoly i := - X i
  mulLaw x y i := by
    rw [eval₂_add,eval₂_X,eval₂_X]
    rfl
  invLaw x i := by
    rw [eval₂_neg,eval₂_X]
    rfl
  mulDegree _ := weighted_one _ ((totalDegree_add _ _).trans (by simp))
    (by rintro (_|_) <;> rfl)
  invDegree _ := weighted_one _ (by simp) (fun _ => rfl)

theorem closed (r : ℕ) : ChainLaw.Closed (law r).coord := by
  intro x y hx hy i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  refine ⟨a+b,?_⟩
  change (law r).coord x i + (law r).coord y i = _
  rw [ha,hb,Int.cast_add]

abbrev table (r : ℕ) (hs : 0 < s) (hd : 2 ≤ D) : Table r s D where
  G := GroupAt r
  law := law r
  zero := rfl
  sorted := monotone_const
  closed := closed r
  positive := hs
  bound _ := hs
  product _ := by
    intro m
    simp only [law,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_X]
    split_ifs <;> norm_num <;> omega
  inverse _ := by
    intro m
    simp only [law,coeff_neg,coeff_X]
    split_ifs <;> norm_num <;> omega

def linear (v : Space r) (n : ℤ) : GroupAt r :=
  Multiplicative.ofAdd ((n:ℝ) • v)

theorem first (v : Space r) (hs : 0 < s) (hd : 2 ≤ D) :
    Table.diff (T := table r hs hd) (linear v) = fun _ => Multiplicative.ofAdd v := by
  funext n
  apply Multiplicative.toAdd.injective
  change ((↑(n+1:ℤ):ℝ) • v) + -((n:ℝ) • v) = v
  rw [Int.cast_add,Int.cast_one,add_smul,one_smul]
  abel

theorem higher (v : Space r) (hs : 0 < s) (hd : 2 ≤ D) (k : ℕ) :
    (Table.diff (T := table r hs hd))^[k+2] (linear v) = fun _ => 1 := by
  induction k with
  | zero =>
    rw [Function.iterate_succ_apply',Function.iterate_one,first]
    funext n
    simp [Table.diff]
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 from rfl,Function.iterate_succ_apply',ih]
    funext n
    simp [Table.diff]

theorem adapted (v : Space r) (hs : 0 < s) (hd : 2 ≤ D) :
    (table r hs hd).Adapted (linear v) := by
  intro k _ i hi n
  change 1 < k at hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k from hi)
  rw [higher]
  rfl

end Torus
end SarnakK.Hecke.CoordinateInverse
