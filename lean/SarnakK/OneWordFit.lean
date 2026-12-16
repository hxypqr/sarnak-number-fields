module

public import SarnakK.DisplacedFit
public import SarnakK.RowSample

/-!
# Simultaneous control of all shifts by fitting a single word

The enlarged loss is linear plus quadratic in a single prediction
error. Its normalization is by the size of the original cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RowSample
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k n : ℕ} {B : RowFrame e k} (d : RowSample B n)
    (E : Finset (𝓞 K)) (s : Finset (𝓞 K)) (j : 𝓞 K)

def oneError (z : B.Period n) (x : 𝓞 K) : ℝ :=
  let a := B.f n (d.pick z) x + d.F z x
  a ^ 2 + |a|

theorem oneError_nonneg (z : B.Period n) (x : 𝓞 K) : 0 ≤ d.oneError z x :=
  add_nonneg (sq_nonneg _) (abs_nonneg _)

def oneCost (z : B.Period n) : ℝ :=
  enlargedCost (principalRow (B.T n)) z (cube e (B.P n)) E (d.oneError z)

theorem oneCost_nonneg (z : B.Period n) : 0 ≤ d.oneCost E z :=
  enlargedCost_nonneg _ _ _ _ (d.oneError_nonneg z)

theorem fit_of_oneCost (hC : cube e (B.P n) ⊆ E) :
    letI := B.qall n
    d.fit ≤ 𝔼 z, d.oneCost E z := by
  let _ := B.qall n
  unfold fit
  refine Finset.expect_le_expect fun z _ => ?_
  rw [Finset.expect_eq_sum_div_card]
  unfold oneCost enlargedCost
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hC
    (fun x _ _ => mul_nonneg (wordMark_nonneg _ _ _) (d.oneError_nonneg z x)))
  intro x _
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (wordMark_nonneg _ _ _)

theorem gap_of_oneCost
    (hs : ∀ t ∈ s, ∀ p ∈ B.T n, ∀ x ∈ cube e (B.P n), x + (t-j)*p ∈ E)
    (hv : ∀ z i x t, d.V z i x t = -d.F z (x.val + (t-j)*i.val)) :
    letI := B.qall n
    d.gap s j ≤ 𝔼 z, (s.card : ℝ) * d.oneCost E z := by
  let _ := B.qall n
  unfold gap
  refine Finset.expect_le_expect fun z _ => ?_
  simp only [Finset.mul_sum,Finset.expect_sum_comm]
  have hsum : (s.card : ℝ) * d.oneCost E z = ∑ _t ∈ s, d.oneCost E z := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [hsum]
  refine Finset.sum_le_sum fun t ht => ?_
  let a (i : ↥(B.T n)) := (t-j)*i.val
  have ha (i) : a i ∈ principalRow (B.T n) i :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  refine le_trans ?_ (enlargedCost_displace (principalRow (B.T n)) z (cube e (B.P n))
    E (d.oneError z) (d.oneError_nonneg z) a ha (fun i => hs t ht i.val i.property))
  refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (labelWeight_nonneg _ _ _ _)
  rw [hv]
  have he (u v : ℝ) : |-u-v| ≤ (v+u)^2 + |v+u| := by
    rw [show -u-v = -(v+u) by ring,abs_neg]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact he _ _

theorem fit_gap_of_oneCost (hC : cube e (B.P n) ⊆ E)
    (hs : ∀ t ∈ s, ∀ p ∈ B.T n, ∀ x ∈ cube e (B.P n), x + (t-j)*p ∈ E)
    (hv : ∀ z i x t, d.V z i x t = -d.F z (x.val + (t-j)*i.val)) :
    letI := B.qall n
    d.fit + d.gap s j ≤ (1 + (s.card : ℝ)) * 𝔼 z, d.oneCost E z := by
  let _ := B.qall n
  have h := add_le_add (d.fit_of_oneCost E hC) (d.gap_of_oneCost E s j hs hv)
  rw [add_mul,one_mul,Finset.mul_expect]
  exact h

end SarnakK.RowSample
