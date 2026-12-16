module

public import SarnakK.PlaneKCubicLattice
public import SarnakK.RealizeKPeriodicRound

/-!
# Integral reduction of arbitrary trilinear coefficients

We keep the integer part of each coefficient inside the jet and
assign its fractional part to the observable on the unit chart.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open Derivative.Lattice
open Derivative.Periodic (axis by_axis)

abbrev Tri (r : ℕ) := V r →ₗ[ℝ] Form r

def tensor (i j k : Fin r) : Tri r :=
  (LinearMap.proj i).smulRight ((LinearMap.proj j).smulRight (LinearMap.proj k))

def integralPart (T : Tri r) : Tri r :=
  ∑ i, ∑ j, ∑ k, (⌊T (axis i) (axis j) (axis k)⌋:ℝ) • tensor i j k

theorem integral_eval (T : Tri r) (x y z : V r) : integralPart T x y z =
    ∑ i, ∑ j, ∑ k, (⌊T (axis i) (axis j) (axis k)⌋:ℝ) * (x i * (y j * z k)) := by
  simp only [integralPart,tensor,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,LinearMap.proj_apply,smul_eq_mul]

theorem integral_whole (T : Tri r) (m : Fin r → ℤ) :
    whole (integralPart T (embed m) (embed m) (embed m)) := by
  rw [integral_eval]
  refine whole.sum fun i => whole.sum fun j => whole.sum fun k => ?_
  exact ⟨⌊T (axis i) (axis j) (axis k)⌋ * (m i * (m j * m k)),by
    simp only [embed,Int.cast_mul]⟩

theorem tensor_expand (T : Tri r) (x y z : V r) :
    T x y z = ∑ i, ∑ j, ∑ k, T (axis i) (axis j) (axis k) * (x i * (y j * z k)) := by
  conv_lhs =>
    rw [by_axis x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [by_axis y]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [by_axis z]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem tensor_error (T : Tri r) (x y z : V r) :
    |T x y z - integralPart T x y z| ≤ (r:ℝ)^3 * (‖x‖ * (‖y‖ * ‖z‖)) := by
  have hsum (f : Fin r → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ (r:ℝ)*B :=
    Derivative.Periodic.sum_bound h
  rw [tensor_expand T x y z,integral_eval]
  simp only [← Finset.sum_sub_distrib,pow_succ,pow_zero,one_mul,mul_assoc]
  refine hsum _ _ fun i => hsum _ _ fun j => hsum _ _ fun k => ?_
  rw [← sub_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · exact (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le
  simp only [abs_mul]
  gcongr
  · exact abs_coord _ _
  · exact abs_coord _ _
  exact abs_coord _ _

end SarnakK.Hecke.CoordinateInverse.Cubic
