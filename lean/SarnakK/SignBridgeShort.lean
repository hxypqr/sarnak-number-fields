module

public import SarnakK.SignBridgePacking
public import SarnakK.SignBridgeLimits
public import SarnakK.BallSupply

/-!
# Packing after lowering the first test

Here the side of the box is shorter than the top scale by a
subpower factor. The resulting growth in the coefficient cap is
absorbed by the same concentration threshold as for the mixed
Gram entries.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter Topology PrimeTransfer Hecke
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem lowered_side_large (r N : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ H : ℕ, P ≤ 2^(r*bandIndex P) * H → N ≤ H := by
  filter_upwards [bandIndex_subpower r 0 2,eventually_ge_atTop (N^2)] with P hp hn H hh
  have h₁ : (2^(r*bandIndex P) : ℕ)^2 ≤ P := by
    simp only [add_zero] at hp
    exact_mod_cast hp
  have h₂ : 2^(r*bandIndex P) ≤ H := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^(r*bandIndex P))
    rw [← sq]
    exact h₁.trans hh
  have hs : N^2 ≤ H^2 := (hn.trans hh).trans (by rw [sq]; exact Nat.mul_le_mul_right _ h₂)
  by_contra! he
  exact (not_lt_of_ge hs) (pow_lt_pow_left₀ he (Nat.zero_le _) (by decide))

theorem lowered_side_cap (d r P H : ℕ) (h : P ≤ 2^(r*bandIndex P) * H) :
    5/4 * (P:ℝ)^d ≤ auxiliaryCeiling d r P * (H:ℝ)^d := by
  have hm : (P:ℝ) ≤ (2:ℝ)^(r*bandIndex P) * H := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm d)
    (by positivity : (0:ℝ) ≤ 5/4)).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc,auxiliaryCeiling,pow_succ,
    mul_comm (r*bandIndex P) d,← mul_assoc d,mul_comm (5/4:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
    (by positivity)

theorem lowered_caps (e : Coordinates K) (Q : BallSupply K) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, P ≤ 2^(r*bandIndex P) * 2^m →
      TopCap e (2^m) (Q.T P) (auxiliaryCeiling dK r P) c := by
  obtain ⟨c,hc,h⟩ := ideal_rows e
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^dK) atTop atTop :=
    (tendsto_pow_atTop (by exact (Module.finrank_pos (R := ℚ) (M := K)).ne')).comp
      tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [lowered_side_large r N,hx.eventually (eventually_gt_atTop ((2:ℝ)^dK / (3/4)))]
    with P hn hb m hm
  have hprime (x : 𝓞 K) (hx : x ∈ Q.T P) := (Q.bounds P x hx).1
  refine ⟨?_,principal_primes_coprime _ hprime (Q.inj P),fun p h => (hprime _ h).ne_zero,
    zero_lt_one.trans_le (auxiliaryCeiling_one _ _ _),hc,?_,?_⟩
  · intro x hx
    apply dyadic_prime_coprime m (Ideal.isPrime_of_prime (hprime _ hx))
    have hlo : (2:ℝ)^dK < 3/4 * (P:ℝ)^dK := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp hb
    exact_mod_cast hlo.trans_le (Q.bounds _ _ hx).2.1
  · exact fun x hx => (Q.bounds _ _ hx).2.2.trans (lowered_side_cap _ _ _ _ hm)
  intro x hx
  exact hN _ (hn _ hm) (fun y : ↥(cube e (2^m)) => -y.val)
    (neg_cube_injective e _) (neg_cube_diameter e) _ (hprime _ hx).ne_zero

end SarnakK.OrdinaryLaw
