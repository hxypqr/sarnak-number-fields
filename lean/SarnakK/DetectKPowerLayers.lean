module

public import SarnakK.DetectKDouble

/-! # Comparing powers modulo a filtration layer -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Subgroup
open scoped commutatorElement

variable {G Y : Type} [Group G] [Group Y] {i j k n m : ℕ}

namespace Layers

variable {F : Layers G} {a b c x y z w : G}

variable {f g : ℕ → G}

theorem diff_trans (F : Layers G) (h : x*y⁻¹ ∈ F.H i) (h' : y*z⁻¹ ∈ F.H i) :
    x*z⁻¹ ∈ F.H i := by
  simpa only [mul_assoc,inv_mul_cancel_left] using (F.H _).mul_mem h h'

theorem diff_refl (F : Layers G) (x : G) (i : ℕ) : x*x⁻¹ ∈ F.H i := by simp

theorem diff_pow (F : Layers G) (hx : x ∈ F.H i) (ha : x*y⁻¹ ∈ F.H j) (n : ℕ) :
    x^n*(y^n)⁻¹ ∈ F.H j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' y]
    exact F.diff_mul hx ha ih

theorem pow_comm (F : Layers G) (hx : x ∈ F.H i) (hy : y ∈ F.H j) (n : ℕ) :
    (x*y)^n * (x^n*y^n)⁻¹ ∈ F.H (i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : y^n*x*(x*y^n)⁻¹ ∈ F.H (i+j) := by
      rw [mul_inv_rev,← mul_assoc]
      rw [Nat.add_comm i j]
      exact F.comm ((F.H _).pow_mem hy n) hx
    have h₂ := F.diff_mul ((F.H _).pow_mem hx n) (F.diff_refl _ _) h₁
    have h₃ := F.diff_mul ((F.H 0).pow_mem ((F.H _).mul_mem (F.start hx) (F.start hy)) n)
      ih (F.diff_refl x _)
    rw [← mul_assoc] at h₂
    have h₄ := F.diff_trans h₃ h₂
    rw [pow_succ,pow_succ x,pow_succ y,← mul_assoc _ x y,← mul_assoc (x^n*x),mul_assoc (x^n) x (y^n)]
    exact F.diff_mul ((F.H _).mul_mem ((F.H 0).pow_mem ((F.H _).mul_mem
      (F.start hx) (F.start hy)) n) (F.start hx)) h₄ (F.diff_refl y _)

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
