module

public import SarnakK.DetectKBoxCharacter

/-! # The alternating horizontal bi-character in the square-group identity -/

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

namespace Box

variable {φ : G × G → ℝ}


variable (h : F.square.reduced.Additive φ)

include h

theorem vert_comm (hx : x ∈ F.H 1) (hy : y ∈ F.H 2) : bracket φ x y = 0 := by
  rw [bracket,commutatorElement_def,vert_mul h (F.conj hx hy) ((F.H _).inv_mem hy),
    vert_conj h hx hy,vert_inv h hy,add_neg_cancel]

theorem antisymm (hx : x ∈ F.H 1) (hy : y ∈ F.H 1) :
    bracket φ y x = -bracket φ x y := by
  rw [bracket,bracket,← commutatorElement_inv x y,vert_inv h (F.comm hx hy)]

theorem bracket_left (hy : y ∈ F.H 1) : F.reduced.Additive (fun x => bracket φ x y) := by
  intro x hx z hz
  have hx' : x ∈ F.H 1 := hx
  have hz' : z ∈ F.H 1 := hz
  change bracket φ (x*z) y = bracket φ x y + bracket φ z y
  rw [bracket,commutatorElement_mul_left_eq_conj_mul,
    vert_mul h (F.conj hx' (F.comm hz' hy)) (F.comm hx' hy),
    vert_conj h hx' (F.comm hz' hy),add_comm]
  rfl

theorem bracket_right (hx : x ∈ F.H 1) : F.reduced.Additive (bracket φ x) := by
  intro y hy z hz
  have hy' : y ∈ F.H 1 := hy
  have hz' : z ∈ F.H 1 := hz
  rw [antisymm h ((F.H _).mul_mem hy' hz') hx,
    show bracket φ (y*z) x = bracket φ y x + bracket φ z x from bracket_left h hx y hy z hz,
    antisymm h hy' hx,antisymm h hz' hx]
  ring

theorem bracket_pow (hx : x ∈ F.H 1) (hy : y ∈ F.H 1) (n : ℕ) :
    bracket φ (x^n) y = n*bracket φ x y :=
  (bracket_left h hy).pow (show x ∈ F.reduced.H 0 from hx) n

theorem vert_factor (hx : x ∈ F.H 1) (ha : a ∈ F.H 1)
    (hy : y ∈ F.H 2) (hz : z ∈ F.H 2) (n : ℕ) :
    vertical φ ((a⁻¹*y*a)*(a⁻¹*⁅x^n,a⁆*a)*z⁻¹) =
      vertical φ y - vertical φ z + n*bracket φ x a := by
  have ht (v : G) (hv : v ∈ F.H 2) :
      a⁻¹*v*a ∈ F.H 2 ∧ vertical φ (a⁻¹*v*a) = vertical φ v := by
    have hi := (F.H _).inv_mem ha
    simpa only [inv_inv] using And.intro (F.conj hi hv) (vert_conj h hi hv)
  have h₁ := ht y hy
  have h₂ := ht _ (F.comm ((F.H _).pow_mem hx n) ha)
  rw [vert_mul h ((F.H _).mul_mem h₁.1 h₂.1) ((F.H _).inv_mem hz),
    vert_mul h h₁.1 h₂.1,h₁.2,h₂.2,vert_inv h hz,show vertical φ ⁅x^n,a⁆ = n*bracket φ x a from bracket_pow h hx ha n]
  ring

end Box
end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
