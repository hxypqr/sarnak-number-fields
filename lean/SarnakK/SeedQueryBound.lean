module

public import SarnakK.SeedPenalty

/-!
# Uniform control of the total lost weight over all query sites

Clearing denominators simultaneously lets us apply the same tilted
estimate with the same constants at every site of the finite cylinder.
The loss grows linearly in the number of queries.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α β J : Type} [Field K] [NumberField K] [Fintype J]
    {T : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ T)]

set_option maxHeartbeats 1800000 in
theorem query_bill (hT : T ≠ ⊥)
    (S : Finset α) (p : α → Ideal (𝓞 K)) (ht : ∀ i, T ≤ p i)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (a : 𝓞 K) (u : J → 𝓞 K) (ha : IsCoprime (Ideal.span {a}) (⨅ i ∈ S, p i))
    (B : Finset β) (b : β → 𝓞 K)
    (hr : ∀ d ∈ B, T ≤ Ideal.span {b d*a}) (hn : ∀ d ∈ B, b d*a ≠ 0)
    {t U : ℝ} (ht' : 0 < t) (hU : 0 ≤ U) (m j : ℕ) :
    let w := fun i => (Ideal.absNorm (p i) : ℝ)⁻¹
    let μ := ∑ d ∈ B, invNorm (b d*a)
    0 < μ → (∀ d ∈ B, ∃ F ⊆ S, F.card = m ∧
      (j:ℝ) + t ≤ (∑ i ∈ S, w i) - (∑ i ∈ F, w i) ∧ ∀ i ∈ F, b d ∈ p i) →
    μ⁻¹ * (∑ i ∈ B, 𝔼 z, penalty T B (fun d => b d*a) b (fun d s => b d*u s) U i z) ≤
      Fintype.card J * ((∑ i ∈ S, w i) / t^2 +
        μ⁻¹ * (U * (((∑ i ∈ S, w i) / ((m:ℝ)+1))^j * symMass S w m))) := by
  intro w μ hμ hf
  rw [penalty_mean B (fun d => b d*a) b (fun d s => b d*u s) hr hn U]
  exact (sum_le_sum (s := univ) (fun s _ =>
    query_tail hT S p ht hc a (u s) ha B b hr hn ht' hU m j hμ hf)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])

end SarnakK.Seed
