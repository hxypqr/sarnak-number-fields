module

public import SarnakK.SeedCut
public import SarnakK.SeedQueryBound

/-!
# Both tails of the initial multiplicity distribution

The centre uses denominator one and zero displacement. The high tail
is first estimated with a fixed divisor, then averaged using the
reciprocal-norm distribution. The full statement controls the lost
density of the cut weight.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.Seed
open Finset NumberField
open scoped Classical BigOperators

variable {K α β γ : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    [Fintype (𝓞 K ⧸ T)] {S : Finset α} {p : α → Ideal (𝓞 K)}
    {L : Finset γ} {q : γ → Ideal (𝓞 K)} {B : Finset β} {d : β → 𝓞 K} {m : ℕ}

def primeMass (S : Finset α) (p : α → Ideal (𝓞 K)) : ℝ :=
  ∑ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹

def lowerLoss (S : Finset α) (p : α → Ideal (𝓞 K)) (m j : ℕ) (t U μ : ℝ) : ℝ :=
  primeMass S p / t^2 +
    μ⁻¹ * (U * ((primeMass S p / ((m:ℝ)+1))^j *
      symMass S (fun i => (Ideal.absNorm (p i) : ℝ)⁻¹) m))

theorem small_mass_bound {F : Finset α} (hF : F ⊆ S) (he : F.card = m)
    {η : ℝ} (hw : ∀ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹ ≤ η) :
    primeMass F p ≤ m * η := by
  rw [← he]
  simpa only [primeMass,sum_const,nsmul_eq_mul] using
    sum_le_sum (s := F) fun i hi => hw i (hF hi)

set_option maxHeartbeats 1300000 in
theorem LabelData.low (D : LabelData S p L q B d m) (hT : T ≠ ⊥)
    (ht : ∀ i, T ≤ p i) (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hr : ∀ i ∈ B, T ≤ Ideal.span {d i}) (hn : ∀ i ∈ B, d i ≠ 0)
    {μ t U η : ℝ} (hm : ∑ i ∈ B, invNorm (d i) = μ) (hμ : 0 < μ)
    (ht' : 0 < t) (hU : 0 ≤ U) {j : ℕ}
    (hw : ∀ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹ ≤ η)
    (hj : (j:ℝ) + t ≤ primeMass S p - m*η) :
    seedProb T B d μ (fun z => if weakCount T B d z < U then 1 else 0) ≤
      lowerLoss S p m j t U μ := by
  have ha : IsCoprime (Ideal.span {(1:𝓞 K)}) (⨅ i ∈ S, p i) := by
    rw [Ideal.span_singleton_one,← Ideal.one_eq_top]
    exact isCoprime_one_left
  have h := query_tail hT S p ht hc 1 0 ha B d
    (by simpa only [mul_one] using hr) (by simpa only [mul_one] using hn) ht' hU m j
  simp only [mul_one,hm,mul_zero,map_zero,add_zero] at h
  refine h hμ ?_
  intro k hk
  let F := S.filter fun i => d k ∈ p i
  have hf : F ⊆ S := filter_subset _ _
  have he : F.card = m := D.small_size k hk
  exact ⟨F,hf,he,hj.trans (sub_le_sub_left (small_mass_bound hf he hw) _),
    fun _ hi => (mem_filter.mp hi).2⟩

set_option maxHeartbeats 1500000 in
theorem LabelData.high (D : LabelData S p L q B d m) (hT : T ≠ ⊥)
    (ht : ∀ i, T ≤ p i) (hs : ∀ i, T ≤ q i)
    (hp : ∀ i ∈ S, (p i).IsPrime) (hq : ∀ i ∈ L, (q i).IsPrime)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hl : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → IsCoprime (q i) (q j))
    {μ t V : ℝ} (hm : ∑ i ∈ B, invNorm (d i) = μ) (hμ : 0 < μ)
    {j N : ℕ} (hN : 0 < N) (ht' : 0 < t) (hj : primeMass S p + t ≤ j)
    (hV : (((m+j).choose m * (1+N) : ℕ) : ℝ) ≤ V) :
    seedProb T B d μ (fun z => if V < weakCount T B d z then 1 else 0) ≤
      primeMass S p / t^2 + primeMass L q / N := by
  let C := primeMass S p / t^2 + primeMass L q / N
  have he : ∑ k ∈ B, (μ⁻¹ * invNorm (d k)) * C = C := by
    rw [← sum_mul,← mul_sum,hm,inv_mul_cancel₀ hμ.ne',one_mul]
  refine le_trans ?_ he.le
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (inv_nonneg.mpr hμ.le) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  refine le_trans ?_ (D.upper hT ht hs hp hq hc hl hk hN ht' hj)
  refine expect_le_expect fun x _ => ?_
  dsimp only
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (hV.trans_lt h₁)).elim
  · exact zero_le_one
  · exact le_rfl

end SarnakK.Seed
