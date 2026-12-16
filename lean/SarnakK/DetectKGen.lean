module

public import SarnakK.DetectKFlow

/-!
# Lattice generators in order of increasing degree

The real flow of the i-th unit lattice vector has the prescribed
linear coordinate in grade i and vanishes on all earlier axes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting PowerPath Polynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ}

def arrangement (X : PolynomialSpace e) := (degree_order X.degree).choose

def generator (X : PolynomialSpace e) (i : X.I) :=
  X.coord.symm (Pi.single i (1:ℝ))

theorem order_degree {i j : X.I} (h : X.arrangement i ≤ X.arrangement j) :
    X.degree i ≤ X.degree j := (degree_order X.degree).choose_spec _ _ h

theorem gen_coord (X : PolynomialSpace e) (i : X.I) : X.coord (X.generator i) = Pi.single i 1 :=
  X.coord.apply_symm_apply _

theorem gen_mem (hg : X.ExactGrid) (i : X.I) : X.generator i ∈ X.lattice := by
  apply (hg _).mpr
  intro j
  rw [X.gen_coord,Pi.single_apply]
  split
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩

namespace CentralData

variable (A : X.CentralData s M)

def ray (i : X.I) (t : ℝ) := A.flow (X.generator i) t

theorem ray_int (hg : X.ExactGrid) (i : X.I) (z : ℤ) :
    A.ray i z ∈ X.lattice := by
  rw [ray,A.flow_int]
  exact X.lattice.zpow_mem (gen_mem hg i) z

theorem ray_axis (t : ℝ) : A.ray A.j t = A.Z.z t := by
  have hg : X.generator A.j = A.Z.z 1 := by
    apply X.coord.injective
    rw [X.gen_coord]
    funext i
    rw [A.axis,Pi.single_apply]
  apply X.coord.injective
  funext i
  let c := if i = A.j then (1:ℝ) else 0
  have he : A.powerPoly (X.generator A.j) i = C c * Polynomial.X := by
    apply on_naturals
    intro n
    rw [← A.flow_coord,A.flow_nat,hg,A.axis_power,A.axis,one_mul,eval_mul,eval_C,eval_X]
    unfold c
    split <;> simp
  rw [ray,A.flow_coord,he,eval_mul,eval_C,eval_X,A.axis]
  unfold c
  split <;> simp

include A in
theorem gen_power {i j : X.I} (hji : X.degree j ≤ X.degree i) (n : ℕ) :
    X.coord ((X.generator i)^n) j = (n:ℝ) * (Pi.single i (1:ℝ) : X.I → ℝ) j := by
  induction n with
  | zero => rw [pow_zero,A.law.zero,Pi.zero_apply,Nat.cast_zero,zero_mul]
  | succ n ih =>
    unfold generator at ih ⊢
    rw [pow_succ,(X.high_axis A.law A.positive _ hji 1).1,ih,Nat.cast_succ,add_mul,one_mul]

theorem ray_head {i j : X.I} (hj : X.degree j ≤ X.degree i) (t : ℝ) :
    X.coord (A.ray i t) j = (Pi.single i t : X.I → ℝ) j := by
  have hp : A.powerPoly (X.generator i) j =
      Polynomial.X * C ((Pi.single i (1:ℝ) : X.I → ℝ) j) := by
    apply on_naturals
    intro n
    rw [← A.flow_coord,A.flow_nat,A.gen_power hj,eval_mul,eval_X,eval_C]
  rw [ray,A.flow_coord,hp,eval_mul,eval_X,eval_C,Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem ray_starts (i : X.I) (t : ℝ) : starts X.degree (X.degree i) (X.coord (A.ray i t)) := by
  intro j hj
  have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
  rw [A.ray_head hj.le,Pi.single_eq_of_ne hne]

theorem ray_step (x : X.G) {i j : X.I} (hji : X.arrangement j ≤ X.arrangement i) (t : ℝ) :
    X.coord (x*A.ray i t) j = X.coord x j + (Pi.single i t : X.I → ℝ) j := by
  have hj := order_degree hji
  rw [A.product_add (A.starts_one x) (A.ray_starts i t) j (by omega),A.ray_head hj]

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
