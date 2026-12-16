module

public import SarnakK.RaisingBridgeSmoothMark

/-!
# Ordered divisor marks and a prime in the other window

A prime outside the primary family preserves every ordered multiplicity.
No condition on repeated factors of the marked integer is necessary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i u : ℕ} {q : 𝓞 K}

theorem orderedMass_norm_cast (P : Finset (𝓞 K)) (j : ℕ) (n : 𝓞 K) :
    (‖orderedMass P j n‖ : ℂ) = orderedMass P j n := by
  induction j generalizing n with
  | zero => simp [orderedMass]
  | succ j ih =>
    let a (p : 𝓞 K) := if p ∣ n then ‖orderedMass P j (quotient p n)‖ / realMass P else 0
    have ha : 0 ≤ ∑ p ∈ P, a p := by
      have hm : 0 ≤ realMass P := Finset.sum_nonneg fun _ _ => by positivity
      exact Finset.sum_nonneg fun p _ => by unfold a; split <;> positivity
    have he : ((∑ p ∈ P, a p : ℝ) : ℂ) = orderedMass P (j+1) n := by
      rw [Complex.ofReal_sum,orderedMass]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold a
      split <;> simp only [Complex.ofReal_div,realMass_cast,ih,Complex.ofReal_zero]
    rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem orderedMass_prime_mul (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hq : Prime (Ideal.span {q})) (hne : ∀ p ∈ P, Ideal.span {p} ≠ Ideal.span {q})
    (j : ℕ) (n : 𝓞 K) : orderedMass P j (q*n) = orderedMass P j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [orderedMass,orderedMass]
    refine Finset.sum_congr rfl fun p h => ?_
    have hpr := Ideal.isPrime_of_prime (hp p h)
    have hqp : q ∉ Ideal.span {p} := by
      intro hh
      exact hne p h (((Ideal.isPrime_of_prime hq).isMaximal_of_ne_bot hq.ne_zero).eq_of_le
        hpr.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hh)).symm
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hz := (prime_sign (hp p h)).1
      rw [mul_left_comm q p m,ite_eq_left (dvd_mul_right p _),ite_eq_left (dvd_mul_right p _),
        quotient_mul hz,quotient_mul hz,ih]
    have hf : ¬p ∣ q*n := by
      intro hq'
      exact hd (Ideal.mem_span_singleton.mp
        ((hpr.mem_or_mem (Ideal.mem_span_singleton.mpr hq')).resolve_left hqp))
    simp [hd,hf]

theorem orderedMass_dyadic_mul (hp : P ⊆ A.T (2^i)) (hi : i ≠ u)
    (hq : q ∈ A.T (2^u)) (j : ℕ) (n : 𝓞 K) :
    orderedMass P j (q*n) = orderedMass P j n := by
  refine orderedMass_prime_mul (fun p h => (A.bounds _ p (hp h)).1) (A.bounds _ q hq).1 ?_ j n
  intro p h he
  exact hi (dyadic_ideal_unique A.T A.inj A.bounds i u p (hp h) q hq he).1

end SarnakK.PrimeTransfer
