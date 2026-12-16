module

public import Mathlib

/-!
# Successive masses of products of distinct prime ideals

Double counting a product with one distinguished factor gives both
upper and lower bounds. Comparing two orders directly cancels the
small mass of the initial family in the rare-event estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical

variable {α : Type}

def symMass (S : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard k, ∏ i ∈ A, w i

theorem symMass_zero (S : Finset α) (w : α → ℝ) : symMass S w 0 = 1 := by
  simp [symMass,powersetCard_zero]

theorem symMass_nonneg (S : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (k : ℕ) : 0 ≤ symMass S w k :=
  sum_nonneg fun _ h => prod_nonneg fun i hi => hw i ((mem_powersetCard.mp h).1 hi)

variable [DecidableEq α]

private theorem erase_factor (S : Finset α) (w : α → ℝ) (k : ℕ) {i : α} (hi : i ∈ S) :
    (∑ A ∈ (S.powersetCard (k+1)).filter (fun A => i ∈ A), ∏ j ∈ A, w j) =
      ∑ A ∈ (S.powersetCard k).filter (fun A => i ∉ A), (∏ j ∈ A, w j) * w i := by
  refine sum_bij' (fun A _ => A.erase i) (fun A _ => insert i A) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨hA,ha⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hs,by rw [card_erase_of_mem ha,hc]; omega⟩,notMem_erase i A⟩
  · intro A h
    obtain ⟨hA,ha⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hi hs,by rw [card_insert_of_notMem ha,hc]⟩,mem_insert_self _ _⟩
  · exact fun A h => insert_erase (mem_filter.mp h).2
  · exact fun A h => erase_insert (mem_filter.mp h).2
  · intro A h
    exact (prod_erase_mul _ w (mem_filter.mp h).2).symm

theorem symMass_succ (S : Finset α) (w : α → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * symMass S w (k+1) =
      ∑ A ∈ S.powersetCard k, (∏ i ∈ A, w i) * (∑ i ∈ S \ A, w i) := by
  have hl (A : Finset α) (h : A ∈ S.powersetCard (k+1)) :
      ((k:ℝ) + 1) * (∏ j ∈ A, w j) =
        ∑ i ∈ S, if i ∈ A then (∏ j ∈ A, w j) else 0 := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,hc]
    push_cast
    rfl
  have hr (A : Finset α) :
      (∏ j ∈ A, w j) * (∑ i ∈ S \ A, w i) =
        ∑ i ∈ S, if i ∉ A then (∏ j ∈ A, w j) * w i else 0 := by
    rw [mul_sum,← sum_filter]
    have h : S.filter (fun i => i ∉ A) = S \ A := by ext; simp
    rw [h]
  unfold symMass
  rw [mul_sum,sum_congr rfl hl]
  simp_rw [hr]
  rw [sum_comm, sum_comm (s := S.powersetCard k)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,← sum_filter]
  exact erase_factor S w k hi

end SarnakK.Seed
