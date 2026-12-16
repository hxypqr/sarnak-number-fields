module

public import SarnakK.RaisingBridgeReindex

/-!
# Restoring weighted prime sums on a common grid

The prime weights sum to one. Thus a uniform restoration error for
each term also controls an average or an off-diagonal pair average.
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
theorem HarmonicGrid.weighted_uniform (a : 𝓞 K → 𝓞 K → ℂ) {B : ℝ}
    (ha : ∀ d : ↥P, ∀ x v, ‖G.read (a d.val) x v‖ ≤ B) (x : X) (v : V) :
    ‖G.read (∑ p ∈ P, primeWeight P p • a p) x v‖ ≤ B := by
  rw [G.weighted_read F hw,LabelData.combine,Finset.sum_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ d, F.w d * B := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (F.hw d)]
      exact mul_le_mul_of_nonneg_left (ha d x v) (F.hw d)
    _ = _ := by rw [← Finset.sum_mul,F.wSum,one_mul]

omit [∀ d, Fintype (L d)] in
include hw in
theorem HarmonicGrid.restore_weighted [Nonempty V] (a : 𝓞 K → 𝓞 K → ℂ) (b : 𝓞 K → ℂ)
    (hb : G.covers b) {B : ℝ} (ha : ∀ d : ↥P, ∀ x v, ‖G.read (a d.val) x v‖ ≤ B)
    (hb' : ∀ x v, ‖G.read b x v‖ ≤ B) :
    |testCross (∑ p ∈ P, primeWeight P p • a p) b -
      s * F.frozen (F.combine (fun x d => G.read (a d.val) x)) (G.read b)| ≤ δ * s * B^2 := by
  rw [← G.weighted_read F hw]
  exact G.restore_uniform F.hp F.pSum _ _ hb (G.weighted_uniform F hw a ha) hb'

omit [∀ d, Fintype (L d)] in
include hw in
theorem HarmonicGrid.restore_distinct [Nonempty V] (a : 𝓞 K → 𝓞 K → ℂ)
    (hc : ∀ d : ↥P, G.covers (a d.val)) {B : ℝ}
    (ha : ∀ d : ↥P, ∀ x v, ‖G.read (a d.val) x v‖ ≤ B) :
    |distinctCross P a - s * F.frozenDistinct (fun x d => G.read (a d.val) x)| ≤
    δ * s * B^2 := by
  rw [F.distinct_subtype hw,F.distinct_expand]
  refine weighted_error _ F.hw F.wSum _ _ fun j => ?_
  refine weighted_error _ F.hw F.wSum _ _ fun d => ?_
  by_cases h : d = j
  · simp only [h,ite_true,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg G.error G.scale) (sq_nonneg B)
  rw [ite_eq_right h,ite_eq_right h]
  exact G.restore_uniform F.hp F.pSum _ _ (hc j) (ha d) (ha j)

end SarnakK.PrimeTransfer
