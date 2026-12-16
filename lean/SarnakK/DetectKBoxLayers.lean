module

public import SarnakK.DetectKAffineLayers

/-! # Polynomial paths on the differenced square subgroup -/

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

theorem paired_delta (hg : g ∈ F.poly.H i)
    (hd : f*g⁻¹ ∈ F.poly.H (i+1)) :
    delta 1 f * (delta 1 g)⁻¹ ∈ F.poly.H (i+1+1) := by
  have h₁ := mem_delta hd 1
  have h₂ := F.poly.comm hd (mem_delta hg 1)
  have h₃ : delta 1 f * (delta 1 g)⁻¹ = delta 1 (f*g⁻¹) * ⁅f*g⁻¹,delta 1 g⁆ := by
    funext n
    simp only [commutatorElement_def,delta,shift,Pi.mul_apply,Pi.inv_apply]
    group
  rw [h₃]
  exact (F.poly.H _).mul_mem h₁ (F.poly.down (by omega) h₂)

theorem paired_derive (hg : g ∈ F.poly.H i)
    (hd : f*g⁻¹ ∈ F.poly.H (i+1)) (k : ℕ) :
    derive f k * (derive g k)⁻¹ ∈ F.poly.H (i+k+1) := by
  induction k with
  | zero => exact hd
  | succ k ih => exact paired_delta (mem_derive hg k) ih

theorem pair_derivative (f g : ℕ → G) (k n : ℕ) :
    derive (fun t => (f t,g t)) k n = (derive f k n,derive g k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [derive,delta,shift,Pi.mul_apply,Pi.inv_apply,ih]
    rfl

theorem mem_square (hf : f ∈ F.poly.H i) (hg : g ∈ F.poly.H i)
    (hd : f*g⁻¹ ∈ F.poly.H (i+1)) :
    (fun t => (f t,g t)) ∈ F.square.poly.H i := by
  apply criterion.mpr
  intro k n
  rw [pair_derivative]
  exact ⟨criterion.mp hf k n,criterion.mp hg k n,value (paired_derive hg hd k) n⟩

theorem mem_box (hf : f ∈ F.poly.H 0) (ht : ∀ n, f n ∈ F.H 1)
    (h : ℕ) (ha : a ∈ F.H 1) (hb : b ∈ F.H 1)
    (he : ∀ n, (a⁻¹*f (n+h)*b)*(f n)⁻¹ ∈ F.H 2) :
    (fun n => (a⁻¹*f (n+h)*b,f n)) ∈ F.square.reduced.poly.H 0 := by
  let u := fun _ : ℕ => a⁻¹
  let v := fun _ : ℕ => b
  have hu : u ∈ F.poly.H 1 := const ((F.H _).inv_mem ha)
  have hv : v ∈ F.poly.H 1 := const hb
  have h₁ := mem_shift hf h
  have h₂ := (F.poly.H 0).mul_mem ((F.poly.H 0).mul_mem (F.poly.start hu) h₁) (F.poly.start hv)
  have h₃ : (u*shift h f*v)*f⁻¹ ∈ F.poly.H 1 := by
    have h₄ := (F.poly.H 1).mul_mem ((F.poly.H 1).mul_mem hu (mem_delta hf h)) (F.poly.conj hf hv)
    simpa only [delta,mul_assoc,inv_mul_cancel_left] using h₄
  refine mem_reduced (mem_square h₂ hf h₃) ?_
  exact fun n => ⟨(F.H 1).mul_mem ((F.H 1).mul_mem ((F.H 1).inv_mem ha) (ht (n+h))) hb,ht n,he n⟩

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
