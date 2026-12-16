module

public import SarnakK.DetectKIntrinsic
public import SarnakK.MarkWaveOrderedLaw

/-!
# Polynomial one-parameter subgroups in the intrinsic chart

Interpolate the natural powers in the coordinate degree. Two
applications of polynomial identity give additivity at every pair
of real parameters.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Lifting PowerGrid PowerPath Polynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M)

include A in
theorem nat_powers (x : X.G) (i : X.I) :
    HasDegree (X.degree i) (fun n => X.coord (x^n) i) := by
  refine polynomial_powers A.positive A.law.zero ?_ x i
  intro j
  obtain ⟨p,_,he⟩ := (A.law.formula j).2
  exact ⟨p,X.product_degree _ he,he⟩

def powerPoly (x : X.G) (i : X.I) : Polynomial ℝ := (A.nat_powers x i).choose

theorem power_degree (x : X.G) (i : X.I) :
    (A.powerPoly x i).natDegree ≤ X.degree i := (A.nat_powers x i).choose_spec.1

def flow (x : X.G) (t : ℝ) := X.coord.symm (fun i => (A.powerPoly x i).eval t)

theorem flow_coord (x : X.G) (t : ℝ) (i : X.I) :
    X.coord (A.flow x t) i = (A.powerPoly x i).eval t := by
  rw [flow,Equiv.apply_symm_apply]

theorem flow_nat (x : X.G) (n : ℕ) : A.flow x n = x^n := by
  apply X.coord.injective
  funext i
  rw [A.flow_coord]
  exact ((A.nat_powers x i).choose_spec.2 n).symm

theorem flow_zero (x : X.G) : A.flow x 0 = 1 := by simpa using A.flow_nat x 0

theorem flow_one (x : X.G) : A.flow x 1 = x := by simpa using A.flow_nat x 1

theorem flow_add (z : X.G) (t u : ℝ) : A.flow z (t+u) = A.flow z t * A.flow z u := by
  apply X.coord.injective
  funext i
  obtain ⟨p,_,he⟩ := (A.law.formula i).2
  let P := A.powerPoly z
  let W (v : ℝ) (i : X.I) := C (X.coord (A.flow z v) i)
  let R (a b : X.I → Polynomial ℝ) := specialize (algebraMap ℚ ℝ) p (Sum.elim a b)
  have hL (x y : ℝ) : (R (W x) P).eval y = X.coord (A.flow z x * A.flow z y) i := by
    rw [he]
    unfold R
    rw [eval_specialize]
    congr 1
    funext j
    cases j <;> simp [P,W,A.flow_coord]
  have hR (x y : ℝ) : (R P (W y)).eval x = X.coord (A.flow z x * A.flow z y) i := by
    rw [he]
    unfold R
    rw [eval_specialize]
    congr 1
    funext j
    cases j <;> simp [P,W,A.flow_coord]
  have hl (n : ℕ) : (P i).comp (C (n:ℝ)+Polynomial.X) = R (W n) P := by
    apply on_naturals
    intro m
    rw [eval_comp,eval_add,eval_C,eval_X,hL,A.flow_nat,A.flow_nat,← pow_add,
      ← A.flow_nat,A.flow_coord,Nat.cast_add]
  have hr : (P i).comp (Polynomial.X+C u) = R P (W u) := by
    apply on_naturals
    intro n
    rw [eval_comp,eval_add,eval_X,eval_C,hR,← hL,← hl,eval_comp,eval_add,eval_C,eval_X]
  rw [A.flow_coord,← hR,← hr,eval_comp,eval_add,eval_X,eval_C]

theorem flow_neg (x : X.G) (t : ℝ) : A.flow x (-t) = (A.flow x t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← A.flow_add,add_neg_cancel,A.flow_zero]

theorem flow_int (x : X.G) (n : ℤ) : A.flow x n = x^n := by
  cases n with
  | ofNat n => simpa using A.flow_nat x n
  | negSucc n => rw [Int.cast_negSucc,A.flow_neg,A.flow_nat,zpow_negSucc]

theorem log_flow (x : X.G) (i : X.I) :
    X.lieCoord s x i = (A.powerPoly x i).coeff 1 :=
  Interpolation.blend_coeff ((A.power_degree x i).trans (A.bound i))
    ((A.nat_powers x i).choose_spec.2) 1

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
