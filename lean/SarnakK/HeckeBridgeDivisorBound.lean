module

public import SarnakK.HeckeBridgeProductDifference

/-!
# Value and Lipschitz bounds for Lagrange basis functions on a growing interval
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

variable {L : ℕ} {R : ℝ}

def amp (d : ℕ) (R : ℝ) := 2*((d:ℝ)+1)*(R+1)

theorem amp_nonneg (hr : 0 ≤ R) : 0 ≤ amp d R := by unfold amp; positivity

theorem separation (hne : i ≠ j) (hl : d+1 ≤ L) (hr : 0 ≤ R) :
    (R+1)*L ≤ amp d R * |node (stride d L) i - node (stride d L) j| := by
  refine (mul_le_mul_of_nonneg_left (stride_large hl) (by positivity : 0 ≤ R+1)).trans ?_
  rw [← mul_assoc,mul_comm (R+1)]
  exact mul_le_mul_of_nonneg_left (node_separated hne) (amp_nonneg hr)

theorem divisor_bound (hne : i ≠ j) (hj : j ≤ d) (hl : d+1 ≤ L)
    (hr : 0 ≤ R) (hx : |x| ≤ R*L) :
    |(Lagrange.basisDivisor (node (stride d L) i) (node (stride d L) j)).eval x| ≤ amp d R := by
  have hp := (Nat.cast_pos (α := ℝ)).mpr (stride_pos hl)
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,abs_mul,abs_inv]
  rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (hp.trans_le (node_separated hne))]
  refine (abs_sub _ _).trans ((add_le_add hx (show |node (stride d L) j| ≤ L from ?_)).trans ?_)
  · rw [abs_of_nonneg (by unfold node; positivity)]
    exact node_small hj
  simpa only [add_mul,one_mul] using separation hne hl hr

theorem divisor_lip (hne : i ≠ j) (hl : d+1 ≤ L) (hr : 0 ≤ R) :
    |(Lagrange.basisDivisor (node (stride d L) i) (node (stride d L) j)).eval x -
      (Lagrange.basisDivisor (node (stride d L) i) (node (stride d L) j)).eval y|
      ≤ amp d R * (|x-y| / L) := by
  have hp := (Nat.cast_pos (α := ℝ)).mpr (stride_pos hl)
  have h₁ : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,← mul_sub,
    sub_sub_sub_cancel_right,abs_mul,abs_inv]
  rw [mul_comm,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀
    (hp.trans_le (node_separated hne)) h₁,mul_comm (amp d R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (le_mul_of_one_le_left (Nat.cast_nonneg L) (by linarith : 1 ≤ R+1)).trans
    (separation hne hl hr)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
