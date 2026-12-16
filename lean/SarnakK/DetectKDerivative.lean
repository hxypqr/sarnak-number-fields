module

public import SarnakK.DetectKCurve
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Structure constants as derivatives of the real group law

Each generator column is the derivative of its one-parameter
subgroup at zero. The mixed partial derivative of the group
commutator in that tangent basis gives the constants bounded above.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation Polynomial
open scoped Classical BigOperators commutatorElement

variable {s : ℕ}

theorem RealDegree.first {f : ℝ → ℝ} (h : RealDegree s f) :
    HasDerivAt f (blend s 1 (fun n => f n)) 0 := by
  obtain ⟨P,hp,he⟩ := h
  rw [blend_coeff hp (fun n => he n),funext he]
  simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,Nat.cast_one,mul_one]
    using P.hasDerivAt 0

theorem RealDegree.mixed {f : ℝ → ℝ → ℝ}
    (hu : ∀ t, RealDegree s (f t)) (ht : ∀ u, RealDegree s (fun t => f t u)) :
    HasDerivAt (fun t => deriv (f t) 0)
      (blend s 1 fun n => blend s 1 fun m => f n m) 0 := by
  have he (t : ℝ) := (hu t).first.deriv
  rw [funext he]
  have hh : blend s 1 (fun n => blend s 1 fun m => f n m) =
      blend s 1 (fun m => blend s 1 fun n => f n m) := by
    simp only [blend,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [hh]
  unfold blend
  exact HasDerivAt.fun_sum fun i _ => ((ht ((i+1:ℕ):ℝ)).first).mul_const (Interpolation.gridWeight s 1 i:ℝ)

namespace CentralData

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M : ℕ} (A : X.CentralData s M)

theorem flow_tangent (x : X.G) (i : X.I) :
    HasDerivAt (fun t => X.coord (A.flow x t) i) (X.lieCoord s x i) 0 := by
  simp only [A.flow_coord,A.log_flow]
  simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,Nat.cast_one,mul_one]
    using (A.powerPoly x i).hasDerivAt 0

theorem structure_derivative (i j k : X.I) :
    HasDerivAt (fun t => deriv (fun u => X.coord ⁅A.ray i t,A.ray j u⁆ k) 0)
      (X.columns s (A.structureConstant i j) k) 0 := by
  have he : X.columns s (A.structureConstant i j) = X.tangent s i j :=
    A.firstEquiv.apply_symm_apply _
  rw [he]
  have hh := RealDegree.mixed (s := s) (f := fun t u => X.coord ⁅A.ray i t,A.ray j u⁆ k)
    (fun t => A.curve_degree (A.curve_commutator (const_curve _) (A.ray_curve _)) k)
    (fun u => A.curve_degree (A.curve_commutator (A.ray_curve _) (const_curve _)) k)
  simpa only [ray,A.flow_nat,tangent] using hh

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
