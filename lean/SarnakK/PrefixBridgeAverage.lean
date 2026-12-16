module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A common observation from the prefix data

The weights incorporate the probabilities of the prefix choices.
Their sum may fluctuate with the residue. Its mean-square deviation
from one controls the error made by supplying any missing mass with
the zero word, even on the set where all the weights vanish.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw

variable {ι : Type} [Fintype ι]

def prefixAverage (w a : ι → ℝ) : ℝ :=
  (∑ i, w i * a i) / max 1 (∑ i, w i)

theorem prefixAverage_bound {w a : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, |a i| ≤ 1) :
    |prefixAverage w a| ≤ 1 := by
  have hd : 0 < max 1 (∑ i, w i) := zero_lt_one.trans_le (le_max_left _ _)
  rw [prefixAverage,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_max_right _ _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_of_le_one_right (hw i) (ha i)

theorem prefix_tangent {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a : ι → ℝ) (t z : ℝ) :
    2*z * ((∑ i, w i * a i) - (∑ i, w i) * t) ≤
      (∑ i, w i * (a i - t)^2) + (∑ i, w i) * z^2 := by
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (hw i) (sq_nonneg (a i - t - z))]

theorem prefixAverage_sq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (a : ι → ℝ)
    {t : ℝ} (ht : |t| ≤ 1) :
    (prefixAverage w a - t)^2 ≤
      2 * ((∑ i, w i * (a i - t)^2) + ((∑ i, w i) - 1)^2) := by
  let r := ∑ i, w i
  let d := max 1 r
  let z := (prefixAverage w a - t)/2
  have h₁ : 1 ≤ d := le_max_left _ _
  have h₂ : r ≤ d := le_max_right _ _
  have hd : 0 < d := zero_lt_one.trans_le h₁
  have hm : ∑ i, w i * a i = d * (2*z + t) := by
    have h : 2*z + t = prefixAverage w a := by unfold z; ring
    rw [h,prefixAverage]
    exact (mul_div_cancel₀ _ hd.ne').symm
  have hx : (r-d)^2 ≤ (r-1)^2 := by
    unfold d
    rcases le_total r 1 with hr|hr
    · rw [max_eq_left hr]
    · rw [max_eq_right hr,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
  have ht' : t^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (one_pow _)
  have hy := mul_le_mul_of_nonneg_left ht' (sq_nonneg (r-d))
  have hc := prefix_tangent hw a t z
  rw [hm] at hc
  have hz : prefixAverage w a - t = 2*z := by unfold z; ring
  rw [hz]
  change (2*z)^2 ≤ 2 * ((∑ i, w i * (a i - t)^2) + (r-1)^2)
  change 2*z * (d * (2*z + t) - r*t) ≤ (∑ i, w i * (a i - t)^2) + r*z^2 at hc
  linarith only [hc, hx, hy, sq_nonneg (z - (r-d)*t),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg z), mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)]

end SarnakK.OrdinaryLaw
