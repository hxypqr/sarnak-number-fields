module

public import SarnakK.SeedMatch

/-!
# Packing bound for the total number of marked sites

For each divisor there is just one residue class. Summing the row
estimate over the weaker divisors gives a bound for the number of
eligible sites before any sign samples have been taken.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K β I : Type} [Field K] [NumberField K] [Fintype I]
    {T : Ideal (𝓞 K)} {P : Finset β} {b : β → 𝓞 K}

omit [NumberField K] in
theorem site_count_eq (z : 𝓞 K ⧸ T) (v : I → 𝓞 K) {a : 𝓞 K}
    (h : T ≤ Ideal.span {a}) :
    (∑ i, if Ideal.Quotient.mk T a ∣ z + Ideal.Quotient.mk T (v i) then (1:ℝ) else 0) =
    ((univ.filter (fun i => -Ideal.Quotient.factor h z =
      Ideal.Quotient.mk (Ideal.span {a}) (v i))).card : ℝ) := by
  have he (i : I) : Ideal.Quotient.mk T a ∣ z + Ideal.Quotient.mk T (v i) ↔
      -Ideal.Quotient.factor h z = Ideal.Quotient.mk (Ideal.span {a}) (v i) := by
    rw [quotient_dvd h,map_add,Ideal.Quotient.factor_mk,neg_eq_iff_add_eq_zero]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem total_hit_bound (z : 𝓞 K ⧸ T) (v : I → 𝓞 K)
    (ht : ∀ d ∈ P, T ≤ Ideal.span {b d}) (hn : ∀ d ∈ P, b d ≠ 0) {L : ℝ}
    (hpack : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ∀ u : 𝓞 K ⧸ J,
      ((univ.filter fun i => u = Ideal.Quotient.mk J (v i)).card : ℝ) ≤
        1 + L / (Ideal.absNorm J : ℝ)) :
    (∑ i, weakCount T P b (z + Ideal.Quotient.mk T (v i))) ≤
      P.card + L * ∑ d ∈ P, invNorm (b d) := by
  unfold weakCount
  rw [sum_comm]
  have h (d : β) (hd : d ∈ P) :
      (∑ i, if Ideal.Quotient.mk T (b d) ∣ z + Ideal.Quotient.mk T (v i) then (1:ℝ) else 0) ≤
        1 + L * invNorm (b d) := by
    rw [site_count_eq z v (ht d hd),invNorm,← div_eq_mul_inv]
    exact hpack _ (mt Ideal.span_singleton_eq_bot.mp (hn d hd)) _
  exact (sum_le_sum h).trans_eq (by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum])

omit [NumberField K] in
theorem eligible_size (z : 𝓞 K ⧸ T) (v : I → 𝓞 K) (U : ℝ) :
    ((univ.filter fun i => U ≤ weakCount T P b (z + Ideal.Quotient.mk T (v i))).card : ℝ) * U ≤
      ∑ i, weakCount T P b (z + Ideal.Quotient.mk T (v i)) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ => by rw [weakCount_eq_card]; positivity)

end SarnakK.Seed
