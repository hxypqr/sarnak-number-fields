module

public import SarnakK.RaisingBridgeWrite
public import SarnakK.RaisingBridgeDiagonal

/-!
# Matching the prime sums to the label experiment

The two prime indices include the diagonal in the experiment. A zero
pairing on that diagonal agrees with erasing the fixed prime before
taking the inner harmonic sum.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    (hw : ∀ d, F.w d = primeWeight P d.val)

omit [∀ d, Fintype (L d)] in
include hw in
theorem HarmonicGrid.weighted_read (a : 𝓞 K → 𝓞 K → ℂ) :
    G.read (∑ p ∈ P, primeWeight P p • a p) =
      F.combine (fun x d => G.read (a d.val) x) := by
  rw [← Finset.sum_coe_sort P (fun p => primeWeight P p • a p)]
  funext x v
  simp only [HarmonicGrid.read,LabelData.combine,Finset.sum_apply,Pi.smul_apply,hw]

omit [∀ d, Fintype (L d)] in
include hw in
theorem LabelData.distinct_subtype (a : 𝓞 K → 𝓞 K → ℂ) :
    distinctCross P a =
    ∑ j, F.w j * ∑ d, F.w d * (if d = j then 0 else testCross (a d.val) (a j.val)) := by
  unfold distinctCross
  rw [← Finset.sum_coe_sort P (fun p => primeWeight P p *
    ∑ q ∈ P.erase p, primeWeight P q * testCross (a p) (a q))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (∑ q ∈ P.erase j.val, primeWeight P q * testCross (a j.val) (a q)) =
      ∑ q ∈ P, primeWeight P q * (if q = j.val then 0 else testCross (a q) (a j.val)) := by
    rw [← Finset.sum_erase_add P (fun q => primeWeight P q *
      (if q = j.val then 0 else testCross (a q) (a j.val))) j.property]
    simp only [eq_self,ite_true,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hq).1,testCross_comm]
  rw [h,← Finset.sum_coe_sort P (fun q => primeWeight P q *
    (if q = j.val then 0 else testCross (a q) (a j.val)))]
  simp only [hw,Subtype.val_inj]

theorem weighted_error {D : Type} [Fintype D] (w : D → ℝ)
    (hn : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1)
    (a b : D → ℝ) {e : ℝ} (h : ∀ d, |a d - b d| ≤ e) :
    |(∑ d, w d * a d) - ∑ d, w d * b d| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ d, w d * e := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hn d)]
      exact mul_le_mul_of_nonneg_left (h d) (hn d)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]

omit [NumberField K] [∀ d, Fintype (L d)] in
theorem LabelData.distinct_expand (a : X → ↥P → V → ℂ) :
    s * F.frozenDistinct a =
    ∑ j, F.w j * ∑ d, F.w d *
      (if d = j then 0 else s * ∑ x, F.p x * blockCross (a x d) (a x j)) := by
  simp only [LabelData.frozenDistinct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d = j
  · simp [h]
  simp only [ite_eq_right h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end SarnakK.PrimeTransfer
