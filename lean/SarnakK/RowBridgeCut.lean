module

public import SarnakK.PrefixBridgeCount
public import SarnakK.RowBridgeScale

/-!
# Square-weight collision bounds for injective label families
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open OrdinaryLaw
open scoped NumberField

variable {K ι : Type} [Field K] [NumberField K] {C : ℝ}

/-- Every finite family of distinct ideals above the real cutoff X has
square-weight mass at most 4C/X. The empty family is allowed. -/
theorem square_weight_tail (hC : 1 ≤ C) (hc : PrefixIdealBound K C)
    (p : ι → Ideal (𝓞 K)) (hi : Function.Injective p)
    (s : Finset ι) {X : ℝ} (hX : 1 ≤ X) (hn : ∀ i ∈ s, X < Ideal.absNorm (p i)) :
    (∑ i ∈ s, 1 / (Ideal.absNorm (p i) : ℝ) ^ 2) ≤ 4 * C / X := by
  have hP : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    ((s.sup (fun i => Ideal.absNorm (p i)) : ℕ) : ℝ) (by norm_num : (1 : ℝ) < 2)
  have hm : ∀ i ∈ s, (Ideal.absNorm (p i) : ℝ) ≤ 2^k * X := by
    intro i h
    exact (Nat.cast_le.mpr (Finset.le_sup (f := fun i => Ideal.absNorm (p i)) h)).trans
      (hk.le.trans (le_mul_of_one_le_right (by positivity) hX))
  clear hk
  induction k generalizing s X with
  | zero =>
    have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have h' := hm i hi
      rw [pow_zero,one_mul] at h'
      exact (hn i hi).not_ge h'
    rw [h, Finset.sum_empty]
    positivity
  | succ k ih =>
    let a : ι → Prop := fun i => (Ideal.absNorm (p i) : ℝ) ≤ 2 * X
    have hx : 1 ≤ 2 * X := by linarith
    have hs : ((s.filter a).card : ℝ) ≤ C * (2 * X) := by
      simpa only [Fintype.card_coe] using
        hc (fun i : ↥(s.filter a) => p i.val) (hi.comp Subtype.val_injective) _ hx
          (fun i => (Finset.mem_filter.mp i.property).2)
    have hb := ih (s.filter fun i => ¬a i) hx
      (fun i h => lt_of_not_ge (Finset.mem_filter.mp h).2)
      (fun i h => (hm i (Finset.mem_filter.mp h).1).trans_eq (by ring))
    have ha : (∑ i ∈ s.filter a, 1 / (Ideal.absNorm (p i) : ℝ)^2) ≤
        C * (2 * X) * (1 / X ^ 2) := by
      calc
        _ ≤ ∑ _ ∈ s.filter a, 1 / X ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h := (hn i (Finset.mem_filter.mp hi).1).le
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hs (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not s a]
    refine (add_le_add ha hb).trans_eq ?_
    have : 0 < X := zero_lt_one.trans_le hX
    field_simp
    ring

theorem flagBudget_tail [Fintype ι] (hC : 1 ≤ C) (hc : PrefixIdealBound K C)
    (p : ι → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)] (hi : Function.Injective p)
    (n H : ℕ) (hH : 0 < H) (hn : ∀ i, H^3 < Ideal.absNorm (p i))
    {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    flagBudget (fun i => 𝓞 K ⧸ p i) n H b t 1 ≤ primeBudget n b t 0 1 + 64 * C * b := by
  have hm : 1 ≤ (H : ℝ)^3 := one_le_pow₀ (by exact_mod_cast show 1 ≤ H from hH)
  have hs := square_weight_tail hC hc p hi Finset.univ hm
    (fun i _ => by exact_mod_cast hn i)
  unfold flagBudget primeBudget
  rw [mul_zero,zero_mul,add_zero]
  refine add_le_add le_rfl ?_
  calc
    _ = 16*b*(H : ℝ)^3 * (∑ i, 1 / (Ideal.absNorm (p i) : ℝ)^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ideal_quotient_card]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16*b*(H : ℝ)^3)).trans_eq ?_
      field_simp
      ring

end SarnakK.RecordFit
