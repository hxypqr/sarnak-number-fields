module

public import SarnakK.PowerImageCRT
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The power image modulo a prime power

The powers of a single large-order unit suffice. For powers of two
the unit 5 generates a subgroup of index two once the modulus is at
least four. No coprimality between the exponent and the modulus is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PowerImage

theorem order_power_le_size {b : ℕ} [NeZero b] (d : ℕ) (g : (ZMod b)ˣ) :
    orderOf (g ^ d) ≤ size d b := by
  have hsub : (Submonoid.powers (g ^ d) : Set ((ZMod b)ˣ)) ⊆
      Set.range (fun a : (ZMod b)ˣ => a ^ d) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨g ^ i,by change (g ^ i) ^ d = (g ^ d) ^ i; rw [← pow_mul, ← pow_mul, Nat.mul_comm]⟩
  rw [← Nat.card_submonoidPowers]
  exact Nat.card_mono (Set.toFinite (Set.range fun a : (ZMod b)ˣ => a ^ d)) hsub

theorem order_le_power_image {b d : ℕ} [NeZero b] (hd : 0 < d) (g : (ZMod b)ˣ) :
    orderOf g ≤ d * size d b := by
  have hdiv : orderOf g ∣ d * orderOf (g ^ d) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, pow_orderOf_eq_one]
  exact (Nat.le_of_dvd (Nat.mul_pos hd (orderOf_pos (g ^ d))) hdiv).trans
    (Nat.mul_le_mul_left d (order_power_le_size d g))

theorem large_order_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ g : (ZMod (p ^ k))ˣ, Nat.totient (p ^ k) ≤ 2 * orderOf g := by
  by_cases hc : IsCyclic (ZMod (p ^ k))ˣ
  · have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hg
    exact ⟨g,by rw [hg]; omega⟩
  have hp2 : p = 2 := by
    by_contra hn
    exact hc (ZMod.isCyclic_units_of_prime_pow p hp hn k)
  subst p
  have hk : ¬ k ≤ 2 := fun h => hc ((ZMod.isCyclic_units_two_pow_iff k).mpr h)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2,by omega⟩
  have hu : IsUnit (5 : ZMod (2 ^ (n + 2))) := by
    apply IsOfFinOrder.isUnit
    rw [← orderOf_pos_iff, ZMod.orderOf_five]
    positivity
  have h5 : orderOf hu.unit = 2 ^ n := by
    rw [← orderOf_injective _ Units.coeHom_injective hu.unit, Units.coeHom_apply, IsUnit.unit_spec]
    exact ZMod.orderOf_five n
  have he : Nat.totient (2 ^ (n + 2)) = 2 ^ (n + 1) * (2 - 1) :=
    Nat.totient_prime_pow_succ Nat.prime_two (n + 1)
  refine ⟨hu.unit,le_of_eq ?_⟩
  rw [he, h5, pow_succ, show (2 : ℕ) - 1 = 1 by decide, mul_one, mul_comm]

theorem totient_le_prime_power {p k d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    Nat.totient (p ^ k) ≤ 2 * d * size d (p ^ k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨g,hg⟩ := large_order_prime_power hp k
  rw [mul_assoc]
  exact hg.trans (Nat.mul_le_mul_left 2 (order_le_power_image hd g))

end SarnakK.PowerImage
