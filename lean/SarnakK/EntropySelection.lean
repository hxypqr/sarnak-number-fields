module

public import Mathlib

/-!
# Choosing a single set of messages by an entropy potential

Penalize the cost of a revealed message by the initial potential.
Cross multiplication avoids dividing by total cost. The zero-cost and
zero-potential cases are included. The selected set does not depend on
the public data.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {D B : Type} [Fintype D]

/-- The finite variational argument works even when some individual
increments are negative. -/
theorem select_potential (Φ : Finset D → ℝ) (c : D → ℝ)
    (hp : ∀ G, 0 ≤ Φ G) (hc : ∀ d, 0 ≤ c d) {θ : ℝ} (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      (∑ d, (Φ G - Φ (insert d G))) ≤ Φ ∅ / θ := by
  let C := ∑ d, c d
  have hC : 0 ≤ C := Finset.sum_nonneg fun d _ => hc d
  rcases hC.eq_or_lt with h0 | hC'
  · refine ⟨Finset.univ,?_,?_⟩
    · change C ≤ θ * C
      rw [← h0,mul_zero]
    · simpa using div_nonneg (hp ∅) ht.le
  rcases (hp ∅).eq_or_lt with h0 | h0
  · refine ⟨∅, by simpa using mul_nonneg ht.le hC, ?_⟩
    rw [← h0,zero_div]
    exact Finset.sum_nonpos fun d _ => sub_nonpos.mpr (hp _)
  let L (G : Finset D) := θ * C * Φ G + Φ ∅ * ∑ d ∈ G, c d
  obtain ⟨G,_,hmin⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  have hbudget : (∑ d ∈ G, c d) ≤ θ * C := by
    have h := hmin ∅ (Finset.mem_univ _)
    simp only [L,Finset.sum_empty,mul_zero,add_zero] at h
    apply le_of_mul_le_mul_left _ h0
    linarith only [h,mul_nonneg (mul_nonneg ht.le hC) (hp G)]
  have hstep (d : D) : θ * C * (Φ G - Φ (insert d G)) ≤ Φ ∅ * c d := by
    by_cases hd : d ∈ G
    · rw [Finset.insert_eq_of_mem hd,sub_self,mul_zero]
      exact mul_nonneg h0.le (hc d)
    have h := hmin (insert d G) (Finset.mem_univ _)
    simp only [L,Finset.sum_insert hd] at h
    linarith only [h]
  refine ⟨G,hbudget,(le_div_iff₀ ht).mpr ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun d _ => hstep d
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  apply le_of_mul_le_mul_right _ hC'
  change _ ≤ Φ ∅ * (∑ d, c d)
  calc
    _ = θ * C * (∑ d, (Φ G - Φ (insert d G))) := by ring
    _ ≤ _ := h

variable [Fintype B]

def potential (ω : B → D → ℝ) (H : B → D → Finset D → ℝ) (G : Finset D) : ℝ :=
  ∑ b, ∑ d, ω b d * H b d G

/-- Weights include the probability of the public atom. When H is
conditional entropy, its decrement is conditional mutual information. -/
theorem select_messages (ω : B → D → ℝ) (H : B → D → Finset D → ℝ)
    (c : D → ℝ) (hw : ∀ b d, 0 ≤ ω b d) (hc : ∀ d, 0 ≤ c d)
    (hn : ∀ b d G, 0 ≤ H b d G) (hu : ∀ b d, H b d ∅ ≤ c d)
    {θ : ℝ} (ht : 0 < θ) :
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ θ * ∑ d, c d ∧
      (∑ j, ∑ b, ∑ d, ω b d * (H b d G - H b d (insert j G))) ≤
        (∑ b, ∑ d, ω b d * c d) / θ := by
  have hp (G : Finset D) : 0 ≤ potential ω H G :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => mul_nonneg (hw b d) (hn b d G)
  obtain ⟨G,hG,h⟩ := select_potential _ c hp hc ht
  refine ⟨G,hG,?_⟩
  simp only [mul_sub,Finset.sum_sub_distrib]
  have hbound : potential ω H ∅ ≤ ∑ b, ∑ d, ω b d * c d :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (hu b d) (hw b d)
  have he := h.trans (div_le_div_of_nonneg_right hbound ht.le)
  simpa only [potential,Finset.sum_sub_distrib] using he

end SarnakK.Information
