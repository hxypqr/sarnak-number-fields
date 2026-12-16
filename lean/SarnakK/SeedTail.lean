module

public import SarnakK.SeedRatio

/-!
# A factorial-moment bound under a change of density

A residue with at least k prime hits contains a k-subset. Under the
tilted law the density restricted to the low-multiplicity event has
a deterministic upper bound. Comparing at order m+j directly to order
m avoids separate estimates of two very small probabilities.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {α X : Type} [Fintype X]

theorem hits_majorant (S H : Finset α) (hS : H ⊆ S) (k : ℕ) :
    (if k ≤ H.card then (1:ℝ) else 0) ≤
      ∑ A ∈ S.powersetCard k, if A ⊆ H then (1:ℝ) else 0 := by
  classical
  by_cases h : k ≤ H.card
  · obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr h
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    have hm := mem_powersetCard.mpr (show A ⊆ S ∧ A.card = k from ⟨ha.trans hS,hc⟩)
    rw [ite_eq_left h,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show 1 ≤ ((S.powersetCard k).filter (fun A => A ⊆ H)).card from
      card_pos.mpr ⟨A,mem_filter.mpr ⟨hm,ha⟩⟩)
  · rw [ite_eq_right h]
    exact sum_nonneg fun _ _ => by split <;> norm_num

def HitLaw (S : Finset α) (w : α → ℝ) (H : X → Finset α) : Prop :=
  (∀ x, H x ⊆ S) ∧ ∀ A ⊆ S,
    (𝔼 x, if A ⊆ H x then (1:ℝ) else 0) = ∏ i ∈ A, w i

theorem HitLaw.tail {S : Finset α} {w : α → ℝ} {H : X → Finset α}
    (h : HitLaw S w H) (k : ℕ) :
    (𝔼 x, if k ≤ (H x).card then (1:ℝ) else 0) ≤ symMass S w k := by
  refine (expect_le_expect (fun x _ => hits_majorant S (H x) (h.1 x) k)).trans_eq ?_
  rw [expect_sum_comm]
  exact sum_congr rfl fun A ha => h.2 A (mem_powersetCard.mp ha).1

theorem HitLaw.tilted {S : Finset α} {w : α → ℝ} {H : X → Finset α}
    (h : HitLaw S w H) (hw : ∀ i ∈ S, 0 ≤ w i) (m j : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ)
    (hg : ∀ x, m + j ≤ (H x).card → f x ≤ c)
    (hb : ∀ x, (H x).card < m + j → f x ≤ 0) :
    (𝔼 x, f x) ≤ c * (((∑ i ∈ S, w i) / ((m:ℝ)+1)) ^ j * symMass S w m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((h.tail (m+j)).trans (symMass_ratio S w hw m j)) hc)
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  split
  · rename_i hx
    simpa only [mul_one] using hg x hx
  · rename_i hx
    simpa only [mul_zero] using hb x (lt_of_not_ge hx)

end SarnakK.Seed
