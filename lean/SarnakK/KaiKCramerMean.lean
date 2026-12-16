module

public import SarnakK.KaiKCramerNorm
public import SarnakK.KaiKCramerModel

/-!
# An averaged error estimate for the ideal sieve

Only the first omitted layer of prime divisors needs to be counted.
All products in that layer have norm bounded by the box radius.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {Q N k : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem stratum_sum (e : Coordinates K) (hn : (Q^dK)^k ≤ N) :
    (∑ x ∈ centredBox e N, stratum (primes K Q) k (marked x)) ≤
      ((centredBox e N).card:ℝ) * (2:ℝ)^dK * stratum (primes K Q) k reciprocal := by
  unfold stratum
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun S hs => ?_
  have hS := Finset.mem_powerset.mp hs
  by_cases he : S.card = k
  · simp only [he,ite_true,marked_prod hS]
    have hu := divisor_bound hS
    rw [he] at hu
    have hr : (∏ I ∈ S, reciprocal I) = reciprocal (divisor S) := by
      simp [reciprocal,divisor,map_prod]
    rw [hr]
    exact divisor_density e (divisor_pos hS) (hu.trans hn)
  simp [he]

theorem short_mean (e : Coordinates K) (hQ : 2 ≤ Q) (hn : (Q^dK)^k ≤ N) :
    (𝔼 x ∈ centredBox e N, |primeModel K Q x - shortWeight Q k x|) ≤
      |primeModel K Q 1| * (2:ℝ)^dK * stratum (primes K Q) k reciprocal := by
  let B := centredBox e N
  have hB : 0 < (B.card:ℝ) := by
    have hz : (0:𝓞 K) ∈ B := by simp [B,mem_centredBox]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,hz⟩)
  rw [Finset.expect_eq_sum_div_card,div_le_iff₀ hB]
  refine (Finset.sum_le_sum fun x _ => short_error hQ k x).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (stratum_sum e hn)
    (abs_nonneg (primeModel K Q 1))).trans_eq (by ring)

end SarnakK.PrimeClasses.Kai.Cramer
