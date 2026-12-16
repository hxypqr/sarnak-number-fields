module

public import SarnakK.SeedTails

/-!
# Density and deletion from the same data

One small-prime mass controls the central lower tail and all failed
queries. The upper cut needs only the sum of the reciprocal norms
of the large primes, not their cardinality.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α γ : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    [Fintype (𝓞 K ⧸ T)] {S : Finset α} {p : α → Ideal (𝓞 K)}
    {L : Finset γ} {q : γ → Ideal (𝓞 K)} {B : Finset (𝓞 K)} {m : ℕ}

set_option maxHeartbeats 1500000 in
theorem LabelData.density (D : LabelData S p L q B id m) (hT : T ≠ ⊥)
    (ht : ∀ i, T ≤ p i) (hs : ∀ i, T ≤ q i)
    (hp : ∀ i ∈ S, (p i).IsPrime) (hq : ∀ i ∈ L, (q i).IsPrime)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hl : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → IsCoprime (q i) (q j))
    (hr : ∀ i ∈ B, T ≤ Ideal.span {i}) (hn : ∀ i ∈ B, i ≠ 0)
    {μ t U V η : ℝ} (hm : ∑ i ∈ B, invNorm i = μ) (hμ : 0 < μ)
    (ht' : 0 < t) (hU : 0 ≤ U) (hUV : U ≤ V)
    {j k N : ℕ} (hN : 0 < N) (hk : primeMass S p + t ≤ k)
    (hV : (((m+k).choose m * (1+N) : ℕ) : ℝ) ≤ V)
    (hw : ∀ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹ ≤ η)
    (hj : (j:ℝ) + t ≤ primeMass S p - m*η) :
    1 - (𝔼 z, firstWeight T B id μ U V z) ≤ lowerLoss S p m j t U μ +
      (primeMass S p / t^2 + primeMass L q / N) := by
  have he := weight_integral (d := id) hr hn hm hμ U V hUV
  have hu := D.low hT ht hc hr hn hm hμ ht' hU hw hj
  have hv := D.high hT ht hs hp hq hc hl hm hμ hN ht' hk hV
  dsimp only at he
  linarith only [he,hu,hv]

set_option maxHeartbeats 1800000 in
theorem LabelData.deletions {J : Type} [Fintype J] (D : LabelData S p L q B id m)
    (hT : T ≠ ⊥) (ht : ∀ i, T ≤ p i) (hp : ∀ i ∈ S, (p i).IsPrime)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hr : ∀ i ∈ B, T ≤ Ideal.span {i}) (hn : ∀ i ∈ B, i ≠ 0)
    {μ t U η : ℝ} (hm : ∑ i ∈ B, invNorm i = μ) (hμ : 0 < μ)
    (ht' : 0 < t) (hU : 0 ≤ U) {j : ℕ}
    (hw : ∀ i ∈ S, (Ideal.absNorm (p i) : ℝ)⁻¹ ≤ η)
    (hj : (j:ℝ) + t ≤ primeMass S p - m*η)
    {a : 𝓞 K} (ha : IsCoprime (Ideal.span {a}) (⨅ i ∈ S, p i))
    (havoid : ∀ i ∈ S, a ∉ p i) (b : 𝓞 K → 𝓞 K) (v : J → 𝓞 K)
    (hb : ∀ d ∈ B, b d * a = d) :
    μ⁻¹ * (∑ d ∈ B, 𝔼 z, penalty T B id b (fun d s => b d * v s) U d z) ≤
      Fintype.card J * lowerLoss S p m j t U μ := by
  have hr' (d) (hd : d ∈ B) : T ≤ Ideal.span {b d*a} := by rw [hb d hd]; exact hr d hd
  have hn' (d) (hd : d ∈ B) : b d*a ≠ 0 := by rw [hb d hd]; exact hn d hd
  have hμ' : ∑ d ∈ B, invNorm (b d*a) = μ :=
    (sum_congr rfl fun d hd => congrArg invNorm (hb d hd)).trans hm
  have h := query_bill hT S p ht hc a v ha B b hr' hn' ht' hU m j
  dsimp only at h
  rw [hμ'] at h
  refine le_trans (le_of_eq ?_) (h hμ ?_)
  · refine congrArg (μ⁻¹ * ·) (sum_congr rfl fun d hd => ?_)
    refine expect_congr rfl fun z _ => ?_
    simp only [penalty,id_eq,hb d hd]
  · intro d hd
    let F := S.filter fun i => d ∈ p i
    have hf : F ⊆ S := filter_subset _ _
    have he : F.card = m := D.small_size d hd
    refine ⟨F,hf,he,hj.trans (sub_le_sub_left (small_mass_bound hf he hw) _),?_⟩
    intro i hi
    have hmem : b d*a ∈ p i := by rw [hb d hd]; exact (mem_filter.mp hi).2
    exact ((hp i (hf hi)).mem_or_mem hmem).resolve_right (havoid i (hf hi))

end SarnakK.Seed
