module

public import SarnakK.PlaneKLieSeries

/-!
# Weighted height estimates for Lie polynomials

A variable in layer j is allowed cost n*j. This makes the cost of
one additional bracket independent of n, since every nonzero structure
constant respects the sum of the input layers.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

section
variable [Fintype σ]

structure Controls (B : StructureConstants r s M) (D : ℕ) (w : σ → ℕ) : Prop where
  pos : ∀ i, 0 < w i
  two : 2 ≤ D
  dim : r ≤ D
  size : M ≤ D
  terms : (s+1)^Fintype.card σ ≤ D
  den : ∀ i j k, (B.c i j k).den ∣ D

end

def Family (B : StructureConstants r s M) (D n : ℕ) (w : σ → ℕ)
    (x : Fin r → MvPolynomial σ ℚ) : Prop :=
  ∀ i, Fits D w (B.wt i) (n * B.wt i) (x i)

variable {B : StructureConstants r s M} {w : σ → ℕ}
    {x y : Fin r → MvPolynomial σ ℚ}

namespace Family

theorem zero : Family B D n w 0 := fun _ => Fits.zero

theorem mono (h : Family B D a w x) (hd : 1 ≤ D) (hab : a ≤ b) : Family B D b w x :=
  fun i => (h i).mono hd le_rfl (Nat.mul_le_mul_right _ hab)

theorem neg (h : Family B D n w x) : Family B D n w (-x) := fun i => (h i).neg

theorem add (h : Family B D n w x) (h' : Family B D n w y) (hd : 2 ≤ D) :
    Family B D (n+1) w (x+y) := fun i =>
  ((h i).add (h' i) hd).mono (by omega) le_rfl
    (by rw [Nat.succ_mul]; exact Nat.add_le_add_left (B.pos i) _)

theorem sub (h : Family B D n w x) (h' : Family B D n w y) (hd : 2 ≤ D) :
    Family B D (n+1) w (x-y) := by rw [sub_eq_add_neg]; exact h.add h'.neg hd

variable [Fintype σ]

theorem scale (h : Family B D n w x) (hD : Controls B D w)
    {q : ℚ} (hd : q.den ∣ D) (hq : q.num.natAbs ≤ D) :
    Family B D (n+2) w (fun i => algebraMap ℚ (MvPolynomial σ ℚ) q * x i) := by
  intro i
  have hi : 1 ≤ D := one_le_two.trans hD.two
  have hc : Fits D w 0 1 (C q) := Fits.constant hd hq
  have hp := hc.mul (h i) (hc.card hD.pos (Nat.zero_le _) hD.terms)
  exact hp.mono hi (by omega) (by rw [add_mul]; have := B.pos i; omega)

theorem comm (h : Family B D n w x) (h' : Family B D n w y) (hD : Controls B D w) :
    Family B D (n+5) w (bracket B x y) := by
  intro i
  have hi : 1 ≤ D := one_le_two.trans hD.two
  have hr : (Finset.univ : Finset (Fin r)).card ≤ D := by simpa using hD.dim
  have hterm (j k : Fin r) :
      Fits D w (B.wt i) (n*B.wt i+3)
        (algebraMap ℚ (MvPolynomial σ ℚ) (B.c i j k) * (x j * y k)) := by
    by_cases hc : B.c i j k = 0
    · rw [hc,map_zero,zero_mul]
      exact Fits.zero
    have hw := B.grade i j k hc
    have hq : Fits D w 0 1 (C (B.c i j k)) :=
      Fits.constant (hD.den _ _ _) ((B.num _ _ _).trans hD.size)
    have hp := (h j).mul (h' k) ((h j).card hD.pos (B.bound _) hD.terms)
    have hh := hq.mul hp (hq.card hD.pos (Nat.zero_le _) hD.terms)
    refine hh.mono hi (by omega) ?_
    have hmul := Nat.mul_le_mul_left n hw
    rw [mul_add] at hmul
    omega
  exact (Fits.sum hr (fun j _ => Fits.sum hr (fun k _ => hterm j k))).mono hi le_rfl
    (by rw [add_mul]; have := B.pos i; omega)

end Family
end SarnakK.Hecke.CoordinateInverse.Lie
