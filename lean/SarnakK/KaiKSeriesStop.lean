module

public import SarnakK.PlaneKLieModel
public import Mathlib.GroupTheory.Nilpotent

/-!
# The lower central series of a graded exponential model

The nonlinear terms at weight n+1 depend only on weights through n.
If one factor vanishes through weight n, evaluating both product orders
against the identity gives equal coordinates through weight n+1.
This uses the group law without imposing identities on formal brackets.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie.Model
open Subgroup
open scoped Classical commutatorElement

variable {T : Series} {d s M n : ℕ} (A : Model T d s M)

theorem log_mul_agree {x y x' y' : A.G}
    (hx : Agree A.B n (A.log x) (A.log x'))
    (hy : Agree A.B n (A.log y) (A.log y')) :
    Agree A.B n (A.log (x*y)) (A.log (x'*y')) := by
  rw [A.mul,A.mul]
  exact hx.bch hy T

def logKernel (n : ℕ) : Subgroup A.G where
  carrier := {x | Agree A.B n (A.log x) (A.log 1)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy
    have h := A.log_mul_agree (x := x) (y := y) (x' := 1) (y' := 1) (n := n) hx hy
    rwa [one_mul] at h
  inv_mem' := by
    intro x hx
    change Agree A.B n (A.log x) (A.log 1) at hx
    intro i hi
    rw [A.inv,Pi.neg_apply,hx i hi,A.one,Pi.zero_apply,neg_zero]

theorem log_swap {x : A.G} (hx : x ∈ A.logKernel n) (y : A.G) :
    Agree A.B (n+1) (A.log (x*y)) (A.log (y*x)) := by
  change Agree A.B n (A.log x) (A.log 1) at hx
  have hy : Agree A.B n (A.log y) (A.log y) := fun _ _ => rfl
  intro i hi
  have h₁ := congrFun (A.mul 1 y) i
  have h₂ := congrFun (A.mul y 1) i
  rw [one_mul,bch] at h₁
  rw [mul_one,bch] at h₂
  rw [A.mul,A.mul,bch,bch,hx.series hy T i hi,hy.series hx T i hi]
  linarith only [h₁,h₂]

theorem log_commutator {x : A.G} (hx : x ∈ A.logKernel n) (y : A.G) :
    ⁅x,y⁆ ∈ A.logKernel (n+1) := by
  rw [commutatorElement_def,mul_assoc (x*y),← mul_inv_rev]
  have h := A.log_mul_agree (A.log_swap hx y) (y := (y*x)⁻¹) (y' := (y*x)⁻¹)
    (fun _ _ => rfl)
  rw [mul_inv_cancel] at h
  exact h

theorem lower_central_kernel (n : ℕ) :
    (⊤ : Subgroup A.G).lowerCentralSeries n ≤ A.logKernel n := by
  induction n with
  | zero => exact fun _ _ i hi => (not_le.mpr (A.B.pos i) hi).elim
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    exact commutator_le.mpr fun x hx y _ => A.log_commutator (ih hx) y

theorem lower_central_stop : (⊤ : Subgroup A.G).lowerCentralSeries s = ⊥ := by
  apply bot_unique
  intro x hx
  have h : Agree A.B s (A.log x) (A.log 1) := A.lower_central_kernel s hx
  exact Subgroup.mem_bot.mpr (A.log.injective (funext fun i => h i (A.B.bound i)))

#print axioms lower_central_stop

end SarnakK.Hecke.CoordinateInverse.Lie.Model
