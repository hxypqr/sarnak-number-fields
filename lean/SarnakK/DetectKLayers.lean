module

public import SarnakK.DetectKPairedZero

/-! # Descending commutator filtrations and their square groups -/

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


structure Layers (G : Type) [Group G] where
  H : ℕ → Subgroup G
  down : Antitone H
  comm : ∀ {i j : ℕ} {x y : G}, x ∈ H i → y ∈ H j → ⁅x,y⁆ ∈ H (i+j)


namespace Layers

variable {F : Layers G} {a b c x y z w : G}


theorem start (F : Layers G) (hx : x ∈ F.H i) : x ∈ F.H 0 := F.down (Nat.zero_le _) hx

theorem conj (F : Layers G) (hx : x ∈ F.H i) (hy : y ∈ F.H j) : x*y*x⁻¹ ∈ F.H j := by
  have hh := F.comm (F.start hx) hy
  rw [zero_add] at hh
  simpa only [commutatorElement_def,inv_mul_cancel_right] using (F.H j).mul_mem hh hy

theorem right (F : Layers G) (hx : x ∈ F.H i) (hy : y*x⁻¹ ∈ F.H j) :
    x⁻¹*y ∈ F.H j := by
  simpa only [inv_inv,mul_assoc,inv_mul_cancel,mul_one] using F.conj ((F.H i).inv_mem hx) hy

theorem diff_mul (F : Layers G) (hx : x ∈ F.H i)
    (ha : x*y⁻¹ ∈ F.H k) (hb : z*w⁻¹ ∈ F.H k) :
    x*z*(y*w)⁻¹ ∈ F.H k := by
  have h := (F.H k).mul_mem (F.conj hx hb) ha
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h

theorem diff_inv (F : Layers G) (hx : x ∈ F.H i) (ha : x*y⁻¹ ∈ F.H k) :
    x⁻¹*y⁻¹⁻¹ ∈ F.H k := by
  rw [inv_inv]
  apply F.right hx
  simpa only [mul_inv_rev,inv_inv] using (F.H k).inv_mem ha

theorem diff_comm (F : Layers G) (hy : y ∈ F.H i) (hz : z ∈ F.H j)
    (ha : x*y⁻¹ ∈ F.H (i+1)) (hb : z*w⁻¹ ∈ F.H (j+1)) :
    ⁅x,z⁆ * ⁅y,w⁆⁻¹ ∈ F.H (i+j+1) := by
  have h₁ := F.comm (F.right hy ha) hz
  rw [show i+1+j = i+j+1 by omega] at h₁
  have h₂ := F.comm hy hb
  rw [← Nat.add_assoc] at h₂
  have key : ⁅x,z⁆ * ⁅y,w⁆⁻¹ =
      (y*⁅y⁻¹*x,z⁆*y⁻¹) * (⁅y,z*w⁻¹⁆ * ⁅z*w⁻¹,⁅y,w⁆⁆) := by
    conv_lhs =>
      lhs
      rw [← mul_inv_cancel_left y x,commutatorElement_mul_left_eq_conj_mul]
    rw [show ⁅y,z⁆ = ⁅y,z*w⁻¹⁆*(z*w⁻¹)*⁅y,w⁆*(z*w⁻¹)⁻¹ by
      rw [← commutatorElement_mul_right_eq_mul_conj,inv_mul_cancel_right]]
    rw [commutatorElement_def (z*w⁻¹) ⁅y,w⁆]
    simp only [mul_assoc]
  rw [key]
  exact (F.H _).mul_mem (F.conj hy h₁) ((F.H _).mul_mem h₂
    (F.down (by omega : i+j+1 ≤ j+1+(i+j)) (F.comm hb (F.comm hy
      (by simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using
        (F.H j).mul_mem ((F.H j).inv_mem (F.down (Nat.le_succ _) hb)) hz)))))

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
