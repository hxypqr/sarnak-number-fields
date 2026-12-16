module

public import SarnakK.RealizeKTorus

/-!
# Complex characters as torus tests of bounded complexity

A cyclic character pulled back to the integers is a single fixed
test on a one-dimensional torus, evaluated along a progression.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Torus
open Malcev Real
open scoped Classical BigOperators

variable {s D N : ℕ}

def phase (x : ℝ) : ℂ := Circle.exp (2 * π * x)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add,Circle.exp_add,Circle.coe_mul]

theorem phase_periodic (x : ℝ) (n : ℤ) : phase (x+n) = phase x := by
  have hp : phase n = 1 := by rw [phase,Circle.exp_two_pi_mul_int,Circle.coe_one]
  rw [phase_add,hp,mul_one]

theorem phase_lip (x y : ℝ) : ‖phase x - phase y‖ ≤ 8 * |x-y| := by
  have he : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul,← phase_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,phase_norm,mul_one,phase,Circle.coe_exp,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

def test (x : GroupAt 1) : ℂ := phase (x.toAdd 0)

theorem phase_test (hs : 0 < s) (hd : 8 ≤ D) :
    (table 1 hs (show 2 ≤ D by omega)).BoundedTest test := by
  refine ⟨fun x => ?_,fun x y hy => ?_,fun x y => ?_⟩
  · rw [test,phase_norm]
    exact_mod_cast (show 1 ≤ D by omega)
  · obtain ⟨a,ha⟩ := hy 0
    change y.toAdd 0 = (a:ℝ) at ha
    change phase (x.toAdd 0 + y.toAdd 0) = phase (x.toAdd 0)
    rw [ha,phase_periodic]
  change GroupAt 1 at x y
  change ‖phase (x.toAdd 0) - phase (y.toAdd 0)‖ ≤ D * ‖x.toAdd + -y.toAdd‖
  refine (phase_lip _ _).trans (mul_le_mul (by exact_mod_cast hd) ?_ (abs_nonneg _) (by positivity))
  rw [← Real.norm_eq_abs,sub_eq_add_neg]
  exact norm_le_pi_norm (x.toAdd + -y.toAdd) 0

theorem cyclic_phase [NeZero N] (χ : AddChar (ZMod N) ℂ) :
    ∃ v : Space 1, ∀ n : ℤ, test (linear v n) = χ n := by
  obtain ⟨k,rfl⟩ := (AddChar.zmodAddEquiv (n := N)).surjective χ
  have hk : ((k.val:ℤ) : ZMod N) = k := by simp
  refine ⟨fun _ => (k.val:ℝ)/N,?_⟩
  intro n
  conv_rhs => rw [← hk,AddChar.zmodAddEquiv_apply]
  change (Circle.exp (2*π*((n:ℝ)*((k.val:ℝ)/N))):ℂ) =
    (AddChar.zmod N ((k.val:ℤ):ZMod N) (n:ZMod N):ℂ)
  rw [AddChar.zmod_intCast,Int.cast_natCast,← mul_div_assoc,mul_comm (n:ℝ)]

end SarnakK.Hecke.CoordinateInverse.Torus
