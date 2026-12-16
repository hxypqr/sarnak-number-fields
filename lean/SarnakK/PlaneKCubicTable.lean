module

public import SarnakK.PlaneKCubicLaws
public import SarnakK.PlaneKCubicLattice

/-!
# A rational cubic table of dimension (r+1)² and height at most (r+1)²+2
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

abbrev Ix (r : ℕ) := Fin (dim r)
abbrev Ixx (r : ℕ) := Ix r ⊕ Ix r

def leftOf (i : Ind r) : Ixx r := .inl ((ordered r).symm i)
def rightOf (i : Ind r) : Ixx r := .inr ((ordered r).symm i)

theorem wt_ordered (i : Ind r) : weight ((ordered r).symm i) = wt i := by
  rw [weight,Equiv.apply_symm_apply]

theorem product_size (i : Ix r) :
    Simple (Sum.elim weight weight) (weight i) (dim r+2)
      (prod leftOf rightOf (ordered r i)) :=
  prod_simple (w := Sum.elim weight weight) (e := @leftOf r) (f := @rightOf r)
    (fun i => wt_ordered i) (fun i => wt_ordered i) _

theorem inverse_size (i : Ix r) :
    Simple weight (weight i) (dim r+2) (inv (ordered r).symm (ordered r i)) :=
  inv_simple wt_ordered _

def law (r : ℕ) : GradedGroup (H r) (dim r) where
  coord := coord r
  weight := weight
  positive i := (wt_bounds (ordered r i)).1
  mulPoly i := prod leftOf rightOf (ordered r i)
  invPoly i := inv (ordered r).symm (ordered r i)
  mulLaw b c i := (prod_eval (x := Sum.elim (coord r b) (coord r c))
    (e := leftOf) (f := rightOf) (fun j => read_eq b j) (fun j => read_eq c j) (ordered r i)).symm
  invLaw b i := (inv_eval (x := coord r b) (e := (ordered r).symm) (read_eq b) (ordered r i)).symm
  mulDegree i := (product_size i).deg
  invDegree i := (inverse_size i).deg

abbrev table (h : dim r+2 ≤ D) : Table (dim r) 3 D where
  G := H r
  law := law r
  zero := coord_one r
  sorted := sorted r
  closed := closed r
  positive := by decide
  bound i := (wt_bounds (ordered r i)).2
  product i := (product_size i).height h (by omega)
  inverse i := (inverse_size i).height h (by omega)

end SarnakK.Hecke.CoordinateInverse.Cubic
