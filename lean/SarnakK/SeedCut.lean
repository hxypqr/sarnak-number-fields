module

public import SarnakK.SeedWeight

/-!
# Total mass of the truncated first weight

Both exceptional probabilities refer to the divisor-biased law. No
upper bound for the untruncated density is used in this calculation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K β : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    [Fintype (𝓞 K ⧸ T)] {B : Finset β} {d : β → 𝓞 K}

def seedProb (T : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ T)] (B : Finset β) (d : β → 𝓞 K) (μ : ℝ)
    (f : 𝓞 K ⧸ T → ℝ) : ℝ :=
  ∑ i ∈ B, (μ⁻¹ * invNorm (d i)) * 𝔼 x, f (Ideal.Quotient.mk T (d i) * x)

theorem seedProb_one {μ : ℝ} (hm : ∑ i ∈ B, invNorm (d i) = μ) (hp : 0 < μ) :
    seedProb T B d μ (fun _ => 1) = 1 := by
  simp only [seedProb,Fintype.expect_const,mul_one,← mul_sum,hm,inv_mul_cancel₀ hp.ne']

theorem weight_integral (ht : ∀ i ∈ B, T ≤ Ideal.span {d i}) (hn : ∀ i ∈ B, d i ≠ 0)
    {μ : ℝ} (hm : ∑ i ∈ B, invNorm (d i) = μ) (hp : 0 < μ)
    (U V : ℝ) (huv : U ≤ V) :
    let W := weakCount T B d
    let low := seedProb T B d μ (fun z => if W z < U then 1 else 0)
    let high := seedProb T B d μ (fun z => if V < W z then 1 else 0)
    (𝔼 z, firstWeight T B d μ U V z) + low + high = 1 := by
  intro W low high
  rw [← seedProb_one (T := T) hm hp]
  have hD (f : 𝓞 K ⧸ T → ℝ) : seedProb T B d μ f =
      𝔼 z, μ⁻¹ * weakCount T B d z * f z := density_identity B d ht hn μ f
  unfold low high
  simp only [hD,← expect_add_distrib]
  refine expect_congr rfl fun z _ => ?_
  unfold firstWeight W
  rcases lt_or_ge (weakCount T B d z) U with h|h
  · simp [h,h.not_ge,(h.le.trans huv).not_gt]
  · rcases lt_or_ge V (weakCount T B d z) with hv|hv
    · simp [h,h.not_gt,hv,hv.not_ge]
    · simp [h,h.not_gt,hv,hv.not_gt]

theorem seedProb_nonneg {μ : ℝ} (hp : 0 < μ) {f : 𝓞 K ⧸ T → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ seedProb T B d μ f := by
  exact sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (expect_nonneg fun _ _ => hf _)

theorem weight_integral_le_one (ht : ∀ i ∈ B, T ≤ Ideal.span {d i})
    (hn : ∀ i ∈ B, d i ≠ 0) {μ : ℝ} (hm : ∑ i ∈ B, invNorm (d i) = μ) (hp : 0 < μ)
    (U V : ℝ) (huv : U ≤ V) : (𝔼 z, firstWeight T B d μ U V z) ≤ 1 := by
  have he := weight_integral ht hn hm hp U V huv
  dsimp only at he
  exact le_trans (le_add_of_nonneg_right (seedProb_nonneg hp (fun z => by split <;> norm_num)))
    ((le_add_of_nonneg_right (seedProb_nonneg hp (fun z => by split <;> norm_num))).trans_eq he)

end SarnakK.Seed
