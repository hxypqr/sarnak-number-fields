module

public import SarnakK.PlaneKCubicTri

/-!
# The translated cubic as a path of quadratic jets

Subtracting the highest homogeneous part in the displacement variable
leaves a quadratic. Every left difference along a fixed translation
is constant, including the ordered matrix coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

open Derivative.Lattice
open Derivative.Periodic (axis by_axis)

def cubic (c : ℝ) (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r) (x : V r) :=
  c + L x + B x x + T x x x

variable (c : ℝ) (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r)

def lin (x : V r) : V r →ₗ[ℝ] ℝ :=
  L + B x + B.flip x + T x x + (T x).flip x + (T.flip x).flip x

def quadratic (x : V r) : Form r where
  toFun u := B u + T x u + T u x + (T u).flip x
  map_add' u v := by
    apply LinearMap.ext
    intro t
    simp only [map_add,LinearMap.add_apply,LinearMap.flip_apply]
    abel
  map_smul' c u := by
    apply LinearMap.ext
    intro t
    simp only [map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.flip_apply,
      RingHom.id_apply,smul_add]

theorem lin_eval (x u : V r) :
    lin L B T x u = L u + B x u + B u x + T x x u + T x u x + T u x x := by
  simp [lin]

theorem quadratic_eval (x u v : V r) :
    quadratic B T x u v = B u v + T x u v + T u x v + T u v x := by
  simp [quadratic]

def jet (x : V r) : H r :=
  ⟨x,fun i j => quadratic B T x (axis i) (axis j),
    fun i => lin L B T x (axis i),cubic c L B T x⟩

theorem pair_linear (x : V r) : pair (fun i => L (axis i)) x = L x := by
  conv_rhs => rw [by_axis x]
  simp only [pair,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem bil_form (x y : V r) :
    bil (fun i j => B (axis i) (axis j)) x y = B x y := by
  conv_rhs =>
    rw [by_axis x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [by_axis y]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  unfold bil
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem jet_eval (x t : V r) :
    evalJet (jet c L B T x) t = cubic c L B T (x+t) - T t t t := by
  simp only [evalJet,jet,quad]
  rw [pair_linear (lin L B T x),bil_form (quadratic B T x)]
  simp only [lin_eval,quadratic_eval,cubic,map_add,LinearMap.add_apply]
  abel

theorem jet_step (x y u : V r) :
    jet c L B T (x+u) * (jet c L B T x)⁻¹ =
    jet c L B T (y+u) * (jet c L B T y)⁻¹ := by
  refine jet_ext ?_ ?_ fun t => ?_
  · rw [delta_x,delta_x]
    exact (add_sub_cancel_left x u).trans (add_sub_cancel_left y u).symm
  · funext i j
    change quadratic B T (x+u) (axis i) (axis j) + -quadratic B T x (axis i) (axis j) =
      quadratic B T (y+u) (axis i) (axis j) + -quadratic B T y (axis i) (axis j)
    simp only [quadratic_eval,map_add,LinearMap.add_apply]
    abel
  have h (a : V r) : evalJet (jet c L B T (a+u) * (jet c L B T a)⁻¹) t =
      cubic c L B T (u+t) - cubic c L B T t := by
    have he := eval_delta (jet c L B T (a+u)) (jet c L B T a) (t-a)
    rw [show (jet c L B T a).x+(t-a) = t from add_sub_cancel ..,
      jet_eval,jet_eval,show a+u+(t-a) = u+t by abel,add_sub_cancel] at he
    rw [he]
    abel
  exact (h x).trans (h y).symm

end SarnakK.Hecke.CoordinateInverse.Cubic
