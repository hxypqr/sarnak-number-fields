module

public import SarnakK.DetectKBoxBilinear

/-! # The exact scalar identity on the differenced square orbit -/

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


def part (f : ℕ → G) (x : G) (n : ℕ) := f n*(x^n)⁻¹

theorem part_eq (f : ℕ → G) (x : G) (n : ℕ) : f n = part f x n*x^n := by
  rw [part,inv_mul_cancel_right]

def orbit (f : ℕ → G) (m : ℕ) (a b : G) (n : ℕ) := (a⁻¹*f (n+m)*b, f n)

theorem identity (f : ℕ → G) (m : ℕ) (he : x^m*b = a) (n : ℕ) :
    (a⁻¹*f (n+m)*b)*(f n)⁻¹ =
      (a⁻¹*part f x (n+m)*a)*(a⁻¹*⁅x^n,a⁆*a)*(part f x n)⁻¹ := by
  rw [part_eq f x (n+m),part_eq f x n,pow_add,commutatorElement_def]
  subst a
  group

theorem member (hx : x ∈ F.H 1) (ha : a ∈ F.H 1)
    (hu : ∀ n, part f x n ∈ F.H 2) (he : x^m*b = a) (n : ℕ) :
    (a⁻¹*f (n+m)*b)*(f n)⁻¹ ∈ F.H 2 := by
  rw [identity f m he n]
  have ht (v : G) (hv : v ∈ F.H 2) : a⁻¹*v*a ∈ F.H 2 := by
    simpa only [inv_inv] using F.conj ((F.H _).inv_mem ha) hv
  exact (F.H _).mul_mem ((F.H _).mul_mem (ht _ (hu (n+m)))
    (ht _ (F.comm ((F.H _).pow_mem hx n) ha))) ((F.H _).inv_mem (hu n))

theorem polynomial (hf : f ∈ F.poly.H 0) (ht : ∀ n, f n ∈ F.H 1)
    (hx : x ∈ F.H 1) (ha : a ∈ F.H 1) (hb : b ∈ F.H 1)
    (hu : ∀ n, part f x n ∈ F.H 2) (he : x^m*b = a) :
    orbit f m a b ∈ F.square.reduced.poly.H 0 :=
  mem_box hf ht m ha hb (member hx ha hu he)

theorem formula (h : F.square.reduced.Additive φ)
    (ht : ∀ n, f n ∈ F.H 1) (hx : x ∈ F.H 1) (ha : a ∈ F.H 1)
    (hu : ∀ n, part f x n ∈ F.H 2) (he : x^m*b = a) (n : ℕ) :
    φ (orbit f m a b n) = diagonal φ (f n) +
      (vertical φ (part f x (n+m)) - vertical φ (part f x n)) + n*bracket φ x a := by
  rw [orbit,split h (ht n) (member hx ha hu he n),identity f m he n,
    vert_factor h hx ha (hu (n+m)) (hu n),add_assoc]

end Box
end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
