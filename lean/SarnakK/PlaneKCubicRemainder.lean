module

public import SarnakK.PlaneKCubicTri

/-!
# A uniform Lipschitz estimate for the fractional cubic on the unit chart
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open Derivative.Lattice
open Derivative.Periodic (axis by_axis)

def error (T : Tri r) (x y z : V r) := T x y z - integralPart T x y z

def residual (T : Tri r) (x : V r) := error T x x x

theorem residual_sub (T : Tri r) (x y : V r) :
    residual T x - residual T y =
      error T (x-y) x x + error T y (x-y) x + error T y y (x-y) := by
  simp only [residual,error,map_sub,LinearMap.sub_apply]
  abel

theorem residual_lip (T : Tri r) (x y : V r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |residual T x - residual T y| ≤ 3*(r:ℝ)^3*‖x-y‖ := by
  have hb (u v w : V r) (h : ‖u‖ * (‖v‖ * ‖w‖) ≤ ‖x-y‖) :
      |error T u v w| ≤ (r:ℝ)^3*‖x-y‖ :=
    (tensor_error T _ _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [residual_sub,show 3*(r:ℝ)^3*‖x-y‖ =
    (r:ℝ)^3*‖x-y‖ + (r:ℝ)^3*‖x-y‖ + (r:ℝ)^3*‖x-y‖ by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (hb _ _ _ ?_) (hb _ _ _ ?_))) (hb _ _ _ ?_))
  · exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hx)
  · exact (mul_le_of_le_one_left (by positivity) hy).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
  exact (mul_le_of_le_one_left (by positivity) hy).trans
    (mul_le_of_le_one_left (norm_nonneg _) hy)

end SarnakK.Hecke.CoordinateInverse.Cubic
