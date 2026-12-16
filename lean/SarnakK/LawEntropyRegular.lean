module

public import SarnakK.LawEntropyRun
public import SarnakK.LawEntropyScale

/-!
# The two slot ranges in the entropy schedule

The stage cost is estimated using only the number of slots, their
quotas and a bound on the ratio of the consecutive geometric windows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open EntropyScale CellLaw
open scoped BigOperators

variable {K : Type} [Field K] {B : EntropyPlan K} {u : ℝ}

structure EntropyPlan.Regular (B : EntropyPlan K) (u : ℝ) : Prop where
  one : 1 ≤ u
  log : 1 ≤ Real.log u
  seed : u ≤ B.g₀
  count : ∀ j < depth u, Fintype.card (B.slots j).S = width u
  quotas : ∀ j < depth u, ∀ s, (if j < early u then (Real.log u)^10
    else (slotCount u : ℝ)^6) ≤ (B.slots j).v s
  growth : ∀ j < depth u, B.η j ≤ Real.exp (2 / depth u)

def EntropyPlan.recip (B : EntropyPlan K) (j : ℕ) := ∑ s, ((B.slots j).v s)⁻¹

namespace EntropyPlan.Regular
variable (h : B.Regular u)

include h

theorem stages : 1 ≤ (depth u : ℝ) :=
  (by linarith [h.one] : 1 ≤ 100 * u).trans (Nat.le_ceil _)

theorem positive : 0 < (slotCount u : ℝ) :=
  (zero_lt_one.trans_le h.one).trans_le (slotCount_lower h.one h.log)

theorem early_quota (j : ℕ) (hj : j < early u) :
    B.recip j ≤ 606 / (Real.log u)^8 := by
  have hd := hj.trans_le (early_le_depth h.one)
  have hl := h.log
  have hw : (width u : ℝ) ≤ 606 * (Real.log u)^2 := by
    unfold width
    nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * Real.log u)]
  calc
    _ ≤ ∑ _s : (B.slots j).S, ((Real.log u)^10)⁻¹ := by
      refine Finset.sum_le_sum fun s _ => inv_anti₀ (by positivity) ?_
      simpa only [ite_eq_left hj] using h.quotas j hd s
    _ = (width u : ℝ) * ((Real.log u)^10)⁻¹ := by
      rw [Finset.sum_const,Finset.card_univ,h.count j hd,nsmul_eq_mul]
    _ ≤ 606 * (Real.log u)^2 * ((Real.log u)^10)⁻¹ :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      have hp := zero_lt_one.trans_le hl
      field_simp

theorem late_quota (j : ℕ) (hj : early u ≤ j) (hd : j < depth u) :
    B.recip j ≤ 1 / (slotCount u : ℝ)^5 := by
  have hn := h.positive
  have hw : width u ≤ slotCount u :=
    Nat.le_mul_of_pos_left _ (show 1 ≤ depth u by exact_mod_cast h.stages)
  calc
    _ ≤ ∑ _s : (B.slots j).S, ((slotCount u : ℝ)^6)⁻¹ := by
      refine Finset.sum_le_sum fun s _ => inv_anti₀ (by positivity) ?_
      simpa only [ite_eq_right (not_lt.mpr hj)] using h.quotas j hd s
    _ = (width u : ℝ) * ((slotCount u : ℝ)^6)⁻¹ := by
      rw [Finset.sum_const,Finset.card_univ,h.count j hd,nsmul_eq_mul]
    _ ≤ (slotCount u : ℝ) * ((slotCount u : ℝ)^6)⁻¹ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity)
    _ = _ := by field_simp

theorem mark_sum : (∑ j ∈ Finset.range (depth u), EntropyScale.mark (B.recip j)) ≤
    101 * earlyBound u + lateBound u := by
  rw [← Finset.sum_range_add_sum_Ico _ (early_le_depth h.one)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (early_mark h.log le_rfl)
    refine le_trans (Finset.sum_le_sum (s := Finset.range (early u))
      (g := fun _ => EntropyScale.mark (606 / (Real.log u)^8)) ?_) ?_
    · intro j hj
      unfold EntropyScale.mark
      gcongr
      exact h.early_quota _ (Finset.mem_range.mp hj)
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · refine le_trans ?_ (late_mark h.one h.log le_rfl)
    refine le_trans (Finset.sum_le_sum (s := Finset.Ico (early u) (depth u))
      (g := fun _ => EntropyScale.mark (1 / (slotCount u : ℝ)^5)) ?_) ?_
    · intro j hj
      obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hj
      unfold EntropyScale.mark
      gcongr
      exact h.late_quota _ ha hb
    · rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Real.sqrt_nonneg _)

theorem factor_le (j : ℕ) (hj : j < depth u) :
    B.factor j ≤ Real.exp (1 / depth u) := by
  refine max_le (Real.one_le_exp (by positivity)) (Real.sqrt_le_iff.mpr
    ⟨(Real.exp_pos _).le,(h.growth j hj).trans_eq ?_⟩)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem factor_prod (m : ℕ) (hm : m ≤ depth u) :
    (∏ j ∈ Finset.range m, B.factor j) ≤ Real.exp 1 := by
  have hp := zero_lt_one.trans_le h.stages
  refine le_trans (Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (le_max_left _ _))
    (fun j hj => h.factor_le _ ((Finset.mem_range.mp hj).trans_le hm))) ?_
  rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul,Real.exp_le_exp,
    ← mul_div_assoc,mul_one,div_le_one hp]
  exact Nat.cast_le.mpr hm

end EntropyPlan.Regular
end SarnakK.OrdinaryLaw
