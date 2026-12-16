module

public import SarnakK.RealizeKTable
public import SarnakK.RowSignInverse

/-!
# An elementary envelope for the coordinate conversion

With dimension, order, rational heights and Lipschitz constant
bounded by D, a single enlargement to 2^(D^7) controls the
displacement modulus. A constant increment in the exponent of
the interval inverse bound absorbs this loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical

variable {r s D C z : ℕ}

def budget (C z : ℕ) := 2 ^ ((z+2)^C)

theorem budget_two (C z : ℕ) : 2 ≤ budget C z := by
  unfold budget
  exact Nat.le_self_pow (by positivity) _

theorem law_cost_pow (hr : r ≤ D) (hs : s ≤ D) :
    lawCost r s D ≤ 2 ^ (D * (D+D+2)) := by
  have h : D+1 ≤ 2^D := Nat.lt_two_pow_self
  have h₁ := (Nat.succ_le_succ hs).trans h
  unfold lawCost polyCost
  rw [pow_mul]
  refine (Nat.mul_le_mul (Nat.mul_le_mul
    ((Nat.pow_le_pow_left h₁ (r+r)).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add hr hr))) h) h₁).trans_eq ?_
  rw [pow_succ (2^D) (D+D+1),pow_succ (2^D) (D+D)]

theorem cost_pow (hd : 2 ≤ D) (hr : r ≤ D) (hs : s ≤ D) :
    D * lawCost r s D ^ (s+1) ≤ 2 ^ (D^7) := by
  have ha : D+D+2 ≤ D^3 := by
    have h : 4 ≤ D^2 := by nlinarith
    exact (show D+D+2 ≤ 4*D by omega).trans
      ((Nat.mul_le_mul_right D h).trans_eq (by ring))
  have hb : s+1 ≤ D^2 := by nlinarith
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := D)).le
    (Nat.pow_le_pow_left (law_cost_pow hr hs) (s+1))).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ D^6 + D * D^3 * D^2 :=
      Nat.add_le_add (Nat.le_self_pow (by decide) _)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    _ = D^6*2 := by ring
    _ ≤ D^6*D := Nat.mul_le_mul_left _ hd
    _ = D^7 := by ring

theorem budget_pow (C z : ℕ) :
    2 ^ (budget C z ^ 7) ≤ inverseBound (C+3) z := by
  unfold inverseBound budget
  apply Nat.pow_le_pow_right (by decide)
  rw [← pow_mul,pow_add (z+2) C 3]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ (le_trans (by decide : 7 ≤ 2^3)
    (Nat.pow_le_pow_left (by omega : 2 ≤ z+2) 3))

theorem budget_le (C z : ℕ) : budget C z ≤ inverseBound (C+3) z :=
  ((Nat.le_self_pow (by decide : 7 ≠ 0) (budget C z)).trans
    (Nat.lt_two_pow_self (n := budget C z ^ 7)).le).trans (budget_pow C z)

theorem Table.sized (T : Table r s (budget C z)) (hr : r ≤ budget C z)
    (hs : s ≤ budget C z) : NilSize T.realize s (inverseBound (C+3) z) :=
  T.size (budget_le C z) ((cost_pow (budget_two C z) hr hs).trans (budget_pow C z))

end SarnakK.Hecke.CoordinateInverse
