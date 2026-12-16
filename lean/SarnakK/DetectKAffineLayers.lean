module

public import SarnakK.DetectKDerive

/-! # Constant and linear paths, affine substitution, and normalization -/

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

theorem const (hx : x ∈ F.H i) : (fun _ : ℕ => x) ∈ F.poly.H i := by
  apply of_delta (fun _ => hx)
  convert (F.poly.H (i+1)).one_mem using 1
  funext n
  simp [delta,shift]

theorem linear (hx : x ∈ F.H 1) : (fun n : ℕ => x^n) ∈ F.poly.H 0 := by
  apply of_delta (fun n => (F.H 0).pow_mem (F.start hx) n)
  convert const hx using 1
  funext n
  simp only [delta,shift,Pi.mul_apply,Pi.inv_apply,pow_succ',mul_inv_cancel_right]

theorem affine (hf : f ∈ F.poly.H i) (a b : ℕ) :
    (fun n => f (a+b*n)) ∈ F.poly.H i := by
  apply mem_poly.mpr
  intro k
  induction k generalizing a i f with
  | zero => exact fun n => value hf (a+b*n)
  | succ k ih =>
    have h₁ : shift 1 (fun n => f (a+b*n)) = fun n => f ((a+b)+b*n) := by
      funext n
      simp only [shift]
      rw [show a+b*(n+1) = a+b+b*n by ring]
    have h₂ : delta 1 (fun n => f (a+b*n)) = fun n => delta b f (a+b*n) := by
      funext n
      simp only [delta,shift,Pi.mul_apply,Pi.inv_apply]
      rw [show a+b*(n+1) = a+b*n+b by ring]
    rw [mem_jets,h₁,h₂]
    exact ⟨ih hf _,ih hf _,ih (mem_delta hf b) _⟩

def reduced (F : Layers G) : Layers G where
  H i := F.H (max i 1)
  down := by intro i j hij; exact F.down (by omega)
  comm := by
    intro i j x y hx hy
    exact F.down (by omega : max (i+j) 1 ≤ max i 1+max j 1) (F.comm hx hy)

theorem mem_reduced (hf : f ∈ F.poly.H 0) (h₁ : ∀ n, f n ∈ F.H 1) :
    f ∈ F.reduced.poly.H 0 := by
  refine criterion.mpr ?_
  intro k n
  cases k with
  | zero => exact h₁ n
  | succ k =>
    change _ ∈ F.H (max (0+(k+1)) 1)
    rw [max_eq_left (by omega)]
    exact criterion.mp hf _ _

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
