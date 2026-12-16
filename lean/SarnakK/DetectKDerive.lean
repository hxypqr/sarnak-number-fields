module

public import SarnakK.DetectKSquareLayers

/-! # Iterated one-step difference criterion with no commutativity assumption -/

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

def shift (a : ℕ) (f : ℕ → G) : ℕ → G := fun n => f (n+a)
def delta (a : ℕ) (f : ℕ → G) := shift a f * f⁻¹
def derive (f : ℕ → G) : ℕ → ℕ → G
  | 0 => f
  | k+1 => delta 1 (derive f k)

theorem derive_succ (f : ℕ → G) (k : ℕ) :
    derive f (k+1) = derive (delta 1 f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [derive,ih,derive]

theorem mem_jets : f ∈ (F.jets (k+1)).H i ↔
    shift 1 f ∈ (F.jets k).H i ∧ f ∈ (F.jets k).H i ∧ delta 1 f ∈ (F.jets k).H (i+1) := Iff.rfl

theorem mem_shift (hf : f ∈ F.poly.H i) (a : ℕ) : shift a f ∈ F.poly.H i := by
  induction a with
  | zero => exact hf
  | succ a ih =>
    rw [show shift (a+1) f = shift 1 (shift a f) by funext n; simp [shift,add_comm,add_left_comm]]
    exact mem_poly.mpr fun k => (mem_jets.mp (mem_poly.mp ih (k+1))).1

theorem mem_delta (hf : f ∈ F.poly.H i) (a : ℕ) : delta a f ∈ F.poly.H (i+1) := by
  induction a with
  | zero =>
    rw [show delta 0 f = 1 by change f*f⁻¹ = 1; rw [mul_inv_cancel]]
    exact (F.poly.H _).one_mem
  | succ a ih =>
    have ht := mem_shift hf a
    have h : delta 1 (shift a f) ∈ F.poly.H (i+1) :=
      mem_poly.mpr fun k => (mem_jets.mp (mem_poly.mp ht (k+1))).2.2
    have h' : shift 1 (shift a f) = shift (a+1) f := by
      funext n
      simp [shift,add_comm,add_left_comm]
    simpa only [delta,h',mul_assoc,inv_mul_cancel_left] using (F.poly.H _).mul_mem h ih

theorem mem_derive (hf : f ∈ F.poly.H i) (k : ℕ) : derive f k ∈ F.poly.H (i+k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact mem_delta ih 1

theorem derive_shift (f : ℕ → G) (k a : ℕ) : derive (shift a f) k = shift a (derive f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [derive,ih,derive]
    funext n
    simp [delta,shift,add_assoc,add_comm]

theorem criterion : f ∈ F.poly.H i ↔ ∀ k n, derive f k n ∈ F.H (i+k) := by
  refine ⟨fun h k n => value (mem_derive h k) n,fun h => mem_poly.mpr ?_⟩
  intro m
  induction m generalizing i f with
  | zero => exact h 0
  | succ m ih =>
    rw [mem_jets]
    refine ⟨ih ?_,ih h,ih ?_⟩
    · intro k n
      rw [derive_shift]
      exact h k (n+1)
    intro k n
    rw [← derive_succ,show i+1+k = i+(k+1) by omega]
    exact h (k+1) n

theorem of_delta (hf : ∀ n, f n ∈ F.H i) (hd : delta 1 f ∈ F.poly.H (i+1)) :
    f ∈ F.poly.H i := by
  apply criterion.mpr
  intro k n
  cases k with
  | zero => exact hf n
  | succ k =>
    rw [derive_succ,show i+(k+1) = i+1+k by omega]
    exact criterion.mp hd k n

end Layers
end SarnakK.PrimeTransfer.MarkWave.OneParameter
