module

public import Mathlib

/-!
# Absorbing the local losses in a scalar orbit

An index bounded by B in each prime-power unit group suffices.
Only primes smaller than (2B)² need a separate factor. This gives
a uniform, explicit (non-optimal) constant at the square-root exponent.
-/

@[expose] public section
namespace SarnakK.PowerImage
open scoped BigOperators

theorem prime_power_le {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ 2 * Nat.totient (p ^ k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have h := hp.two_le
    calc
      _ ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem absorb_local {p n C s : ℕ} (hp : p ≤ n) (hn : 0 < n) (hs : n ≤ C * s) :
    n ≤ (if p < C ^ 2 then C ^ 2 else 1) * s ^ 2 := by
  split_ifs with h
  · rw [← mul_pow]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.pow_le_pow_left hs 2)
  · rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * n = n ^ 2 := by ring
      _ ≤ (C * s) ^ 2 := Nat.pow_le_pow_left hs 2
      _ = C ^ 2 * s ^ 2 := mul_pow _ _ _
      _ ≤ n * s ^ 2 := Nat.mul_le_mul_right _ ((le_of_not_gt h).trans hp)

theorem small_prime_cost (s : Finset ℕ) {C : ℕ} (hc : 0 < C) :
    (∏ p ∈ s, if p < C ^ 2 then C ^ 2 else 1) ≤ (C ^ 2) ^ (C ^ 2) := by
  have hsub : s.filter (fun p => p < C ^ 2) ⊆ Finset.range (C ^ 2) := by
    intro p h
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  rw [← Finset.prod_filter, Finset.prod_const]
  exact Nat.pow_le_pow_right (by positivity) hcard

theorem square_bound (f : ℕ → ℕ) {B b : ℕ} (hB : 0 < B) (hb : b ≠ 0)
    (hprod : f b = ∏ p ∈ b.primeFactors, f (p ^ b.factorization p))
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → Nat.totient (p ^ k) ≤ B * f (p ^ k)) :
    b ≤ ((2 * B) ^ 2) ^ ((2 * B) ^ 2) * (f b) ^ 2 := by
  let C := 2 * B
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Nat.prod_primeFactors_pow_factorization hb
    _ ≤ ∏ p ∈ b.primeFactors, (if p < C ^ 2 then C ^ 2 else 1) *
          f (p ^ b.factorization p) ^ 2 := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
      have hk := hprime.factorization_pos_of_dvd hb hdvd
      have hn : 0 < p ^ b.factorization p := pow_pos hprime.pos _
      apply absorb_local (Nat.le_self_pow hk.ne' _) hn
      exact (prime_power_le hprime hk).trans (by
        rw [show C = 2 * B from rfl, mul_assoc]
        exact Nat.mul_le_mul_left 2 (hlocal p _ hprime hk))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow, ← hprod]
      exact Nat.mul_le_mul_right _ (small_prime_cost _ (show 0 < C by unfold C; omega))

end SarnakK.PowerImage
