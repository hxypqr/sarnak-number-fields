module

public import SarnakK.SeedVariance

/-!
# Upper multiplicity under a tilted sample

A generator has m small-prime labels and one distinguished label.
After conditioning on one generator the two counts increase by at
most m and one. No independence between the two counts is assumed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {α β γ X : Type}

theorem divisor_card (D : Finset β) (F : β → Finset α) (r : β → γ)
    (h : Set.InjOn (fun d => (F d,r d)) ↑D) {m : ℕ}
    (hm : ∀ d ∈ D, (F d).card = m) (H : Finset α) (L : Finset γ)
    (hf : ∀ d ∈ D, F d ⊆ H) (hr : ∀ d ∈ D, r d ∈ L) :
    D.card ≤ H.card.choose m * L.card := by
  rw [← card_powersetCard,← card_product]
  exact card_le_card_of_injOn (fun d => (F d,r d))
    (fun d hd => mem_product.mpr ⟨mem_powersetCard.mpr ⟨hf d hd,hm d hd⟩,hr d hd⟩) h

variable [Fintype X] [Nonempty X] {S : Finset α} {w : α → ℝ} {H : X → Finset α}

omit [Nonempty X] in
theorem HitLaw.mean (h : HitLaw S w H) :
    (𝔼 x, ((H x).card : ℝ)) = ∑ i ∈ S, w i := by
  have hx (x : X) : ((H x).card : ℝ) = ∑ i ∈ S, hit H i x := by
    simp only [hit,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.1 x),
      sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hx]
  rw [expect_sum_comm]
  exact sum_congr rfl fun _ hi => h.one hi

omit [Nonempty X] in
theorem HitLaw.markov (h : HitLaw S w H) {N : ℕ} (hN : 0 < N) :
    (𝔼 x, if N < (H x).card then (1:ℝ) else 0) ≤ (∑ i ∈ S, w i) / (N:ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN),expect_mul,← h.mean]
  refine expect_le_expect fun x _ => ?_
  split
  · rename_i hx
    rw [one_mul]
    exact_mod_cast hx.le
  · rw [zero_mul]
    exact Nat.cast_nonneg _

set_option maxHeartbeats 800000 in
theorem HitLaw.too_many (h : HitLaw S w H) {T : Finset γ} {u : γ → ℝ}
    {L : X → Finset γ} (hL : HitLaw T u L)
    (Z : X → X) (C : X → ℕ) (m : ℕ)
    (hc : ∀ x, C x ≤ (H x).card.choose m * (L x).card)
    (h₁ : ∀ x, (H (Z x)).card ≤ m + (H x).card)
    (h₂ : ∀ x, (L (Z x)).card ≤ 1 + (L x).card)
    {j N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    (hj : (∑ i ∈ S, w i) + t ≤ j) :
    (𝔼 x, if (m+j).choose m * (1+N) < C (Z x) then (1:ℝ) else 0) ≤
      (∑ i ∈ S, w i) / t^2 + (∑ i ∈ T, u i) / (N:ℝ) := by
  refine le_trans ?_ (add_le_add (h.chebyshev ht) (hL.markov hN))
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases hi : j < (H x).card
  · have hx : (j:ℝ) < (H x).card := by exact_mod_cast hi
    have hh : t ≤ |((H x).card : ℝ) - ∑ i ∈ S, w i| :=
      le_trans (by linarith only [hx,hj]) (le_abs_self _)
    rw [ite_eq_left hh]
    split <;> split <;> norm_num
  by_cases hk : N < (L x).card
  · rw [ite_eq_left hk]
    split <;> split <;> norm_num
  have hm := (hc (Z x)).trans (Nat.mul_le_mul
    (Nat.choose_le_choose m ((h₁ x).trans (Nat.add_le_add_left (le_of_not_gt hi) m)))
    ((h₂ x).trans (Nat.add_le_add_left (le_of_not_gt hk) 1)))
  rw [ite_eq_right (not_lt.mpr hm),ite_eq_right hk]
  split <;> norm_num

end SarnakK.Seed
