module

public import SarnakK.LawEntropyRegular

/-!
# Vanishing error at every level of a regular run

All bounds hold uniformly in the stopping index. In particular one
may use the terminal and the prefix dictionaries simultaneously.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open EntropyScale Filter Topology NumberField
open scoped BigOperators

variable {K : Type} [Field K] {B : EntropyPlan K} {u : ℝ}

namespace EntropyPlan.Regular

variable (h : B.Regular u)

include h

theorem cost_le (j : ℕ) (hj : j < depth u) : B.cost j ≤
    Real.exp 1 * EntropyScale.mark (B.recip j) + infoCharge B.g₀ (width u) := by
  unfold EntropyPlan.cost
  simp only [h.count j hj]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) ?_
  · refine (le_max_right _ _).trans ((h.factor_le j hj).trans (Real.exp_le_exp.mpr ?_))
    exact div_le_self zero_le_one h.stages
  · unfold infoCharge
    refine add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
    have hg := h.one.trans h.seed
    have h₁ : B.g₀ ≤ B.g j := le_mul_of_one_le_right (zero_le_one.trans hg)
      (one_le_pow₀ (by norm_num))
    linarith only [h₁]

theorem cost_sum (m : ℕ) (hm : m ≤ depth u) :
    (∑ j ∈ Finset.range m, B.cost j) ≤ total u := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (fun j _ _ => B.cost_nonneg j)) ?_
  refine le_trans (Finset.sum_le_sum (fun j hj => h.cost_le j (Finset.mem_range.mp hj))) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,total]
  exact add_le_add (mul_le_mul_of_nonneg_left h.mark_sum (Real.exp_pos _).le)
    (info h.one h.seed)

end EntropyPlan.Regular

variable [NumberField K] {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {A : EntropyState e R U}

theorem EntropyRun.error_bound (F : EntropyRun A B (depth u)) (h : B.Regular u)
    (m : ℕ) (hm : m ≤ depth u) (E : ℝ) :
    F.schedule.bound (Real.sqrt E) m ≤ Real.exp 1 * (Real.sqrt E + total u) := by
  refine mul_le_mul (h.factor_prod m hm) (add_le_add le_rfl (h.cost_sum m hm))
    (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => B.cost_nonneg j))
    (Real.exp_pos _).le

theorem EntropyRun.fits (F : EntropyRun A B (depth u)) (h : B.Regular u)
    (hR : Tendsto R (U : Filter ℕ) atTop) {E : ℝ}
    (hE : ∃ w : EntropyWord A, w.error ≤ E) (m : ℕ) (hm : m ≤ depth u) :
    (F.schedule.history m).Fits (Real.exp 1 * (Real.sqrt E + total u)) :=
  (F.schedule.from_seed hR F.start hE m hm).mono (F.error_bound h m hm E)

omit [NumberField K] in
theorem EntropyScale.error_limit {ι : Type} {l : Filter ι} {x E : ι → ℝ}
    (hx : Tendsto x l atTop) (he : Tendsto E l (𝓝 0)) :
    Tendsto (fun i => Real.exp 1 * (Real.sqrt (E i) + total (x i))) l (𝓝 0) := by
  simpa only [Real.sqrt_zero,add_zero,mul_zero,Function.comp_def] using
    (he.sqrt.add (total_limit.comp hx)).const_mul (Real.exp 1)

end SarnakK.OrdinaryLaw
