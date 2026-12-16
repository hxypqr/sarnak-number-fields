module

public import SarnakK.SeedCut

/-!
# Cost of discarding a query

A divisor is discarded if some translated query has too few eligible
divisors. The penalty sums the indicators of all failing queries, so
it dominates the deletion cost without independence. Each summand has
an exact expression in the finite divisor-biased law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K β J : Type} [Field K] [NumberField K] [Fintype J]
    {T : Ideal (𝓞 K)} (B : Finset β) (d b : β → 𝓞 K) (u : β → J → 𝓞 K)

def penalty (T : Ideal (𝓞 K)) (B : Finset β) (d b : β → 𝓞 K)
    (u : β → J → 𝓞 K) (U : ℝ) (i : β) (z : 𝓞 K ⧸ T) : ℝ :=
  if Ideal.Quotient.mk T (d i) ∣ z then
    ∑ j, if weakCount T B b (z + Ideal.Quotient.mk T (u i j)) < U then (1:ℝ) else 0
  else 0

omit [NumberField K] in
theorem penalty_nonneg (U : ℝ) (i : β) (z : 𝓞 K ⧸ T) :
    0 ≤ penalty T B d b u U i z := by
  unfold penalty
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

omit [NumberField K] in
theorem penalty_ge_one (U : ℝ) (i : β) (z : 𝓞 K ⧸ T)
    (h : Ideal.Quotient.mk T (d i) ∣ z) (j : J)
    (hj : weakCount T B b (z + Ideal.Quotient.mk T (u i j)) < U) :
    1 ≤ penalty T B d b u U i z := by
  rw [penalty,ite_eq_left h]
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) (mem_univ j))
  rw [ite_eq_left hj]

set_option maxHeartbeats 900000 in
theorem penalty_mean [Fintype (𝓞 K ⧸ T)]
    (ht : ∀ i ∈ B, T ≤ Ideal.span {d i}) (hn : ∀ i ∈ B, d i ≠ 0) (U : ℝ)
    {μ : ℝ} :
    μ⁻¹ * (∑ i ∈ B, 𝔼 z, penalty T B d b u U i z) =
    ∑ j, ∑ i ∈ B, (μ⁻¹ * invNorm (d i)) * 𝔼 x : 𝓞 K ⧸ T,
      if weakCount T B b (Ideal.Quotient.mk T (d i) * x +
        Ideal.Quotient.mk T (u i j)) < U then (1:ℝ) else 0 := by
  rw [mul_sum,sum_comm (s := univ) (t := B)]
  refine sum_congr rfl fun i hi => ?_
  let g (z : 𝓞 K ⧸ T) (j : J) :=
    if weakCount T B b (z + Ideal.Quotient.mk T (u i j)) < U then (1:ℝ) else 0
  have hp : 0 < (Ideal.absNorm (Ideal.span {d i}) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h =>
      hn i hi (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))))
  have h := normalized_push (Ideal.Quotient.mk T (d i)) 0 hp
    (fun z => ∑ j, g z j) (principal_mass (ht i hi))
  simp only [add_zero,sub_zero,expect_sum_comm] at h
  simp only [mul_assoc,← mul_sum]
  unfold invNorm
  refine congrArg (fun x : ℝ => μ⁻¹ * x) ?_
  refine Eq.trans ?_ h.symm
  refine expect_congr rfl fun z _ => ?_
  by_cases hz : Ideal.Quotient.mk T (d i) ∣ z <;> simp [penalty,hz,g]

end SarnakK.Seed
