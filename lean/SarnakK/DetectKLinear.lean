module

public import SarnakK.DetectKBoundary

/-!
# Additive coordinates and paths in degree one
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M L B r : ℕ} (A : X.CentralData 1 M)

include A in
theorem linear_coord (x y : X.G) : X.coord (x*y) = X.coord x + X.coord y :=
  funext fun i => A.product_add (A.starts_one x) (A.starts_one y) i (Nat.lt_succ_of_le (A.bound i))

include A in
theorem linear_inv (x : X.G) : X.coord x⁻¹ = -X.coord x := by
  have he := A.linear_coord x x⁻¹
  rw [mul_inv_cancel,A.law.zero] at he
  exact eq_neg_of_add_eq_zero_right he.symm

include A in
theorem linear_difference (x y : X.G) : X.coord (x*y⁻¹) = X.coord x - X.coord y := by
  rw [A.linear_coord,A.linear_inv,sub_eq_add_neg]

include A in
theorem linear_log (x : X.G) : X.lieCoord 1 x = X.coord x := by
  have he : X.lieCoord 1 (1 : X.G) = 0 := by
    have h := A.change_log.zero
    rwa [logMap,← A.law.zero,Equiv.symm_apply_apply,A.law.zero] at h
  funext i
  have hh := A.log_delta (x := x) (y := 1) i (fun j hj =>
    ((A.positive j).not_ge (show X.degree j ≤ 0 by have := A.bound i; omega)).elim)
  rwa [he,A.law.zero,Pi.zero_apply,sub_zero,sub_zero] at hh

include A in
theorem linear_path {g : 𝓞 K → X.G} (h : g ∈ X.paths) (h₀ : g 0 = 1) (a b : 𝓞 K) :
    X.coord (g (a+b)) = X.coord (g a) + X.coord (g b) := by
  have hh : X.iterate g [a,b] 0 ∈ A.layer (1+1) := A.polynomial h [a,b] 0
  rw [A.layer_stop,Subgroup.mem_bot] at hh
  simp only [iterate,diff,zero_add,h₀,inv_one,mul_one] at hh
  rw [mul_inv_eq_one] at hh
  rw [mul_inv_eq_iff_eq_mul.mp hh,A.linear_coord,add_comm]

include A in
theorem path_of_linear {g : 𝓞 K → X.G} (h : ∀ a b, g (a+b) = g a * g b) :
    g ∈ X.paths := by
  apply (A.group_polynomial_iff _).mp
  have he (x a) : X.diff a g x = g a := by
    rw [diff,add_comm,h,mul_inv_cancel_right]
  have hh (l : List (𝓞 K)) (hl : 1 ≤ l.length) :
      ∀ x y, X.iterate g l x = X.iterate g l y := by
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      cases l with
      | nil => exact fun x y => (he x a).trans (he y a).symm
      | cons b l =>
        intro x y
        rw [iterate,diff,diff,ih (by simp) (x+a) x,ih (by simp) (y+a) y,
          mul_inv_cancel,mul_inv_cancel]
  intro l t
  cases l with
  | nil => rw [List.length_nil,A.layer_zero]; exact Subgroup.mem_top _
  | cons a l =>
    cases l with
    | nil => rw [List.length_singleton,A.layer_one]; exact Subgroup.mem_top _
    | cons b l =>
      rw [iterate,diff,hh (b::l) (by simp) (t+a) t,mul_inv_cancel]
      exact Subgroup.one_mem _

theorem axis_single (t : ℝ) :
    X.coord (A.Z.z t) = Pi.single A.j t := by
  funext i
  rw [A.axis,Pi.single_apply]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
