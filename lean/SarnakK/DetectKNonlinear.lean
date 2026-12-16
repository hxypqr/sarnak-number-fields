module

public import SarnakK.DetectKBoxIdentity

/-! # Linearity of a polynomial path modulo the second layer -/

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

theorem telescope (hf : f ∈ F.poly.H i) (n : ℕ) :
    f n*(f 0)⁻¹ ∈ F.H (i+1) := by
  simpa only [delta,shift,Pi.mul_apply,Pi.inv_apply,zero_add] using value (mem_delta hf n) 0

theorem first_linear (hf : f ∈ F.poly.H 0) (h₀ : f 0 = 1) (n : ℕ) :
    Box.part f (f 1) n ∈ F.H 2 := by
  induction n with
  | zero =>
    rw [Box.part,h₀,pow_zero,inv_one,one_mul]
    exact (F.H _).one_mem
  | succ n ih =>
    have h := telescope (mem_delta hf 1) n
    rw [show delta 1 f 0 = f 1 by simp [delta,shift,h₀]] at h
    have h' := F.diff_mul (value (mem_delta hf 1) n) h ih
    simpa only [Box.part,delta,shift,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_right,pow_succ'] using h'

theorem part_poly (hf : f ∈ F.poly.H 0) (hx : x ∈ F.H 1) :
    Box.part f x ∈ F.poly.H 0 := (F.poly.H _).mul_mem hf ((F.poly.H _).inv_mem (linear hx))

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
