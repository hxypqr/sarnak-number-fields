module

public import SarnakK.DetectKBoxLayers

/-! # Real characters on the degree-zero layer -/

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

def Additive (F : Layers G) (φ : G → ℝ) :=
  ∀ x ∈ F.H 0, ∀ y ∈ F.H 0, φ (x*y) = φ x + φ y

namespace Additive

variable {φ : G → ℝ} (h : F.Additive φ)

include h

theorem one : φ 1 = 0 := by
  have h' := h 1 (F.H _).one_mem 1 (F.H _).one_mem
  rw [one_mul] at h'
  linarith

theorem inv (hx : x ∈ F.H i) : φ x⁻¹ = -φ x := by
  have h' := h x (F.start hx) _ ((F.H _).inv_mem (F.start hx))
  rw [mul_inv_cancel,h.one] at h'
  linarith

theorem mul (hx : x ∈ F.H i) (hy : y ∈ F.H j) : φ (x*y) = φ x+φ y :=
  h x (F.start hx) y (F.start hy)

theorem div (hx : x ∈ F.H i) (hy : y ∈ F.H j) : φ (x*y⁻¹) = φ x-φ y := by
  rw [h.mul hx ((F.H _).inv_mem hy),h.inv hy,sub_eq_add_neg]

theorem comm (hx : x ∈ F.H i) (hy : y ∈ F.H j) : φ ⁅x,y⁆ = 0 := by
  have h₁ := F.start hx
  have h₂ := F.start hy
  rw [commutatorElement_def,mul_assoc (x*y),← mul_inv_rev,
    h.div ((F.H _).mul_mem h₁ h₂) ((F.H _).mul_mem h₂ h₁),h.mul hx hy,h.mul hy hx]
  ring

theorem pow (hx : x ∈ F.H i) (n : ℕ) : φ (x^n) = n*φ x := by
  induction n with
  | zero => rw [pow_zero,h.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,h.mul ((F.H _).pow_mem hx n) hx,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem delta_apply (hf : f ∈ F.poly.H i) (a n : ℕ) :
    φ (delta a f n) = φ (f (n+a)) - φ (f n) :=
  h.div (value hf _) (value hf _)

end Additive

variable {φ : G → ℝ}

def refineLayers (h : F.Additive φ) : Layers G where
  H i := {
    carrier := {x | x ∈ F.H i ∧ (2 ≤ i → φ x = 0)}
    one_mem' := ⟨(F.H i).one_mem,fun _ => h.one⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨(F.H i).mul_mem hx hy,fun hi => by rw [h.mul hx hy,hx' hi,hy' hi,zero_add]⟩
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      exact ⟨(F.H i).inv_mem hx,fun hi => by rw [h.inv hx,hx' hi,neg_zero]⟩ }
  down := by
    rintro i j hij x ⟨hx,hx'⟩
    exact ⟨F.down hij hx,fun hi => hx' (hi.trans hij)⟩
  comm := by
    rintro i j x y ⟨hx,_⟩ ⟨hy,_⟩
    exact ⟨F.comm hx hy,fun _ => h.comm hx hy⟩

theorem mem_refine (h : F.Additive φ) (hf : f ∈ F.poly.H 0)
    {a b : ℝ} (he : ∀ n : ℕ, φ (f n) = a+n*b) :
    f ∈ (refineLayers h).poly.H 0 := by
  have h₁ (n : ℕ) : φ (derive f 1 n) = b := by
    change φ (delta 1 f n) = _
    rw [h.delta_apply hf,he,he,Nat.cast_add,Nat.cast_one]
    ring
  have h₂ (k n : ℕ) : φ (derive f (k+2) n) = 0 := by
    induction k generalizing n with
    | zero => rw [derive,h.delta_apply (mem_derive hf _),h₁,h₁,sub_self]
    | succ k ih => rw [derive,h.delta_apply (mem_derive hf _),ih,ih,sub_self]
  apply criterion.mpr
  intro k n
  refine ⟨criterion.mp hf k n,?_⟩
  intro hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
  rw [add_comm,h₂]

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
