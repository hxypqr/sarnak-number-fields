module

public import SarnakK.DetectKAdditiveLayers

/-! # Splitting a character on the square subgroup -/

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


def diagonal (φ : G × G → ℝ) (x : G) := φ (x,x)

def vertical (φ : G × G → ℝ) (x : G) := φ (x,1)

def bracket (φ : G × G → ℝ) (x y : G) := vertical φ ⁅x,y⁆

theorem diag_mem (hx : x ∈ F.H i) : (x,x) ∈ F.square.H i :=
  ⟨hx,hx,by simp⟩

theorem vert_mem (hx : x ∈ F.H (i+1)) : (x,1) ∈ F.square.H i :=
  ⟨F.down (Nat.le_succ _) hx,(F.H _).one_mem,by simpa using hx⟩

theorem paired (ha : a ∈ F.H 1) (hb : b ∈ F.H 1) (h : a*b⁻¹ ∈ F.H 2) :
    (a,b) ∈ F.square.reduced.H 0 := ⟨ha,hb,h⟩

variable (h : F.square.reduced.Additive φ)

include h

theorem diag_add : F.reduced.Additive (diagonal φ) := by
  intro a ha b hb
  exact h _ (diag_mem (show a ∈ F.H 1 from ha)) _ (diag_mem (show b ∈ F.H 1 from hb))

theorem vert_one : vertical φ 1 = 0 := h.one

theorem vert_mul (hx : x ∈ F.H 2) (hy : y ∈ F.H 2) :
    vertical φ (x*y) = vertical φ x + vertical φ y := by
  have h' := h (x,1) (vert_mem hx) (y,1) (vert_mem hy)
  simpa only [Prod.mk_mul_mk,one_mul,vertical] using h'

theorem vert_inv (hx : x ∈ F.H 2) : vertical φ x⁻¹ = -vertical φ x := by
  have h' := vert_mul h hx ((F.H _).inv_mem hx)
  rw [mul_inv_cancel,vert_one h] at h'
  linarith

theorem vert_conj (hx : x ∈ F.H 1) (hy : y ∈ F.H 2) :
    vertical φ (x*y*x⁻¹) = vertical φ y := by
  have hx' : (x,x) ∈ F.square.reduced.H 0 := diag_mem hx
  have hy' : (y,1) ∈ F.square.reduced.H 0 := vert_mem hy
  have h' := h.div ((F.square.reduced.H _).mul_mem hx' hy') hx'
  rw [h.mul hx' hy',add_sub_cancel_left] at h'
  simpa only [Prod.mk_mul_mk,Prod.inv_mk,mul_one,mul_inv_cancel,vertical] using h'

theorem split (hy : y ∈ F.H 1) (hd : x*y⁻¹ ∈ F.H 2) :
    φ (x,y) = diagonal φ y + vertical φ (x*y⁻¹) := by
  have h' := h (x*y⁻¹,1) (vert_mem hd) (y,y) (diag_mem hy)
  rw [add_comm] at h'
  simpa only [Prod.mk_mul_mk,one_mul,inv_mul_cancel_right,diagonal,vertical] using h'

end Box
end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
