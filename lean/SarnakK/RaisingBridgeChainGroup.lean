module

public import SarnakK.RaisingBridgePowerSum
public import SarnakK.RaisingBridgeRescale

/-!
# Charts for arbitrary triangular polynomial groups

The origin and the two group polynomials determine a chart. The
right shifts use the polynomial interpolation of integer powers of
the coordinate generators, including negative powers.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev PowerPath Horizontal MvPolynomial
open scoped Classical

structure ChainGroup (G : Type) [Group G] (r s D : ℕ) where
  coord : G ≃ Space r
  chain : ChainLaw coord
  positive : 0 < s
  mul : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℚ
  inv : Fin r → MvPolynomial (Fin r) ℚ
  mulBound : ∀ i, PolySize s D (mul i)
  invBound : ∀ i, PolySize s D (inv i)
  product : ∀ x y i, coord (x*y) i = (mul i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (coord x) (coord y))
  inverse : ∀ x i, coord (x⁻¹) i = (inv i).eval₂ (algebraMap ℚ ℝ) (coord x)

namespace ChainGroup

variable {G : Type} [Group G] {r s D : ℕ} (A : ChainGroup G r s D)

def graded : GradedGroup G r where
  coord := A.coord
  weight := ChainLaw.weights r s
  positive i := by unfold ChainLaw.weights; positivity
  mulPoly := A.mul
  invPoly := A.inv
  mulLaw := A.product
  invLaw := A.inverse
  mulDegree i := A.chain.mul_weight A.positive i _ (A.mulBound i).degree
    (fun x y => A.product x y i)
  invDegree i := A.chain.inv_weight A.positive i _ (A.invBound i).degree
    (fun x => A.inverse x i)

def gen (i : Fin r) := A.coord.symm (Pi.single i 1)

theorem gen_coord (i : Fin r) : A.coord (A.gen i) = Pi.single i 1 :=
  A.coord.apply_symm_apply _

def poly (i : Fin r) := (A.chain.powers A.mul A.product (A.gen i)).choose

theorem poly_int (i : Fin r) (n : ℤ) (j : Fin r) :
    A.coord (A.gen i ^ n) j = (A.poly i j).eval (n:ℝ) :=
  (A.chain.powers A.mul A.product (A.gen i)).choose_spec n j

theorem gen_nat (i : Fin r) (n : ℕ) (j : Fin r) (hj : j ≤ i) :
    A.coord (A.gen i ^ n) j = if j = i then (n:ℝ) else 0 := by
  induction n with
  | zero => simp [A.chain.zero]
  | succ n ih =>
    rw [pow_succ,A.chain.add _ _ j (.inr fun l hl => by
      rw [A.gen_coord,Pi.single_eq_of_ne (hl.trans_le hj).ne]),ih,A.gen_coord]
    by_cases h : j = i <;> simp [h]

def path (i : Fin r) (t : ℝ) : G := A.coord.symm (fun j => (A.poly i j).eval t)

theorem path_int (i : Fin r) (n : ℤ) : A.path i n = A.gen i ^ n := by
  apply A.coord.injective
  rw [path,Equiv.apply_symm_apply]
  exact funext fun j => (A.poly_int i n j).symm

theorem path_coord (i : Fin r) (t : ℝ) (j : Fin r) (hj : j ≤ i) :
    A.coord (A.path i t) j = if j = i then t else 0 := by
  have he : A.poly i j = if j = i then Polynomial.X else 0 := by
    apply on_naturals
    intro n
    have hx := A.poly_int i (n:ℤ) j
    rw [zpow_natCast,Int.cast_natCast,A.gen_nat i n j hj] at hx
    rw [← hx]
    split <;> simp
  rw [path,Equiv.apply_symm_apply]
  change (A.poly i j).eval t = _
  rw [he]
  split <;> simp

def component {ι : Type} (f g : Fin r → MvPolynomial ι ℝ) (i : Fin r) :=
  bind₁ (Sum.elim f g) (MvPolynomial.map (algebraMap ℚ ℝ) (A.mul i))

theorem component_eval {ι : Type} (f g : Fin r → MvPolynomial ι ℝ) (x : ι → ℝ)
    (a b : G) (ha : coords f x = A.coord a) (hb : coords g x = A.coord b) (i : Fin r) :
    eval x (A.component f g i) = A.coord (a*b) i := by
  have he : (fun j => eval x (Sum.elim f g j)) = Sum.elim (A.coord a) (A.coord b) := by
    funext j
    cases j with
    | inl k => exact congrFun ha k
    | inr k => exact congrFun hb k
  rw [component,substitution_eval,he,eval_map,A.product]

def shiftPoly (i : Fin r) :=
  A.component (ι := Option (Fin r)) (fun j => X (some j))
    (fun j => bind₁ (fun _ => X none) (unitPoly (A.poly i j)))

def diffPoly :=
  A.component (ι := Fin r ⊕ Fin r) (fun j => X (Sum.inl j))
    (fun j => bind₁ (fun k => X (Sum.inr k)) (MvPolynomial.map (algebraMap ℚ ℝ) (A.inv j)))

theorem shift_eq (i : Fin r) (x : Space r) (t : ℝ) :
    coords (A.shiftPoly i) (withParameter x t) =
      A.coord (A.coord.symm x * A.path i t) := by
  funext j
  refine A.component_eval _ _ _ _ _ ?_ ?_ j
  · rw [Equiv.apply_symm_apply]
    funext k
    simp [coords,withParameter]
  rw [path,Equiv.apply_symm_apply]
  funext k
  simp only [coords,substitution_eval,eval_X,withParameter,unitPoly_eval]

theorem diff_eq (x y : Space r) :
    coords A.diffPoly (Sum.elim x y) = A.coord (A.coord.symm x * (A.coord.symm y)⁻¹) := by
  funext j
  refine A.component_eval _ _ _ _ _ ?_ ?_ j
  · rw [Equiv.apply_symm_apply]
    funext k
    simp [coords]
  funext k
  simp only [coords,substitution_eval,eval_X,Sum.elim_inr,eval_map,A.inverse,Equiv.apply_symm_apply]

def chart : Chart r where
  right := A.shiftPoly
  earlier i j hj x t := by
    rw [A.shift_eq,A.chain.add _ _ j (.inr fun l hl => by
      rw [A.path_coord i t l (hl.trans hj).le,ite_eq_right (hl.trans hj).ne]),
      Equiv.apply_symm_apply,A.path_coord i t j hj.le,ite_eq_right hj.ne,add_zero]
  diagonal i x t := by
    rw [A.shift_eq,A.chain.add _ _ i (.inr fun l hl => by
      rw [A.path_coord i t l hl.le,ite_eq_right hl.ne]),
      Equiv.apply_symm_apply,A.path_coord i t i le_rfl,ite_eq_left rfl]
  difference := A.diffPoly
  self x := by rw [A.diff_eq,mul_inv_cancel,A.chain.zero]

end ChainGroup
end SarnakK.PrimeTransfer
