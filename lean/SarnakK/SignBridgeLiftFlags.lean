module

public import SarnakK.SignBridgeLiftMatch

/-!
# Finite incidence tables and their counting bounds
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

variable {α β : Type} [Fintype β]

def flags (S : Finset α) (F : α → Finset β) : Finset (α × β) :=
  (S ×ˢ Finset.univ).filter fun p => p.2 ∈ F p.1

@[simp]
theorem mem_flags {S : Finset α} {F : α → Finset β} {p : α × β} :
    p ∈ flags S F ↔ p.1 ∈ S ∧ p.2 ∈ F p.1 := by
  simp [flags]

theorem card_flags (S : Finset α) (F : α → Finset β) :
    (flags S F).card = ∑ x ∈ S, (F x).card := by
  have h : (flags S F).card = ∑ _p ∈ flags S F, 1 := by simp
  rw [h,flags,Finset.sum_filter,Finset.sum_product]
  simp

theorem card_flags_le {S : Finset α} {F : α → Finset β} {k : ℕ}
    (h : ∀ x ∈ S, (F x).card ≤ k) : (flags S F).card ≤ S.card*k := by
  rw [card_flags]
  simpa using Finset.sum_le_sum h

theorem real_flags (S : Finset α) (F : α → Finset β) :
    ((flags S F).card:ℝ) = ∑ x ∈ S, ((F x).card : ℝ) := by
  rw [card_flags,Nat.cast_sum]

theorem real_flags_le {S : Finset α} {F : α → Finset β} {r : ℝ}
    (h : ∀ x ∈ S, ((F x).card:ℝ) ≤ r) : ((flags S F).card:ℝ) ≤ S.card*r := by
  rw [real_flags]
  simpa using Finset.sum_le_sum h

omit [Fintype β] in
theorem filter_count (S : Finset α) {f : α → ℝ} {r : ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    ((S.filter (fun x => r < f x)).card:ℝ)*r ≤ ∑ x ∈ S, f x := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun x => r < f x) S)
    (fun x hx _ => hf x hx))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le

end SarnakK.SimLift
