module

public import SarnakK.RobustThreshold

/-!
# Rectangles for a factored comparison kernel

Write H for the truncated square, D for the full two-step kernel, and
G for the Gram kernel of the normalized features. To compare H G to D,
test the error H - D once per feature. There is no dependence on the
number of features except through their total squared norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V J : Type} [Fintype V] [Fintype J]

def squareKernel (m : ℝ) (T : V → V → ℝ) (x w : V) : ℝ :=
  m * ∑ y, T w y * T y x

def gram (b : J → V → ℝ) (x w : V) : ℝ := ∑ j, b j x * b j w

theorem sum_squareKernel (m : ℝ) (T : V → V → ℝ) (S : Finset V) (w : V) :
    m * (∑ x ∈ S, squareKernel m T x w) = two m T S w := by
  have hs (y : V) : step m T (ind S) y = m * ∑ x ∈ S, T y x := by
    simp [step, ind, mul_ite, ← Finset.sum_filter]
  change _ = m * ∑ y, T w y * step m T (ind S) y
  simp only [squareKernel, hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem gram_error (m : ℝ) (S Z : Finset V) (B : V → V → ℝ) (b : J → V → ℝ) :
    (m * ∑ w ∈ Z, m * ∑ x ∈ S, B x w * gram b x w) =
      ∑ j, m * ∑ w ∈ Z, m * ∑ x ∈ S, B x w * (b j x * b j w) := by
  simp only [gram, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The hypothesis on the error follows from a two-sided operator
norm estimate by testing on the restrictions of a single vector to
the two sets. The sum in the conclusion is the trace of the Gram
kernel with respect to the vertex measure. -/
theorem rectangle_of_features {m δ : ℝ} (hm : 0 ≤ m)
    (T H : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y)
    (b : J → V → ℝ) (hb : ∀ x w, gram b x w ≤ 1)
    (herror : ∀ (f : V → ℝ) (S Z : Finset V),
      (m * ∑ w ∈ Z, m * ∑ x ∈ S, (H x w - squareKernel m T x w) * (f x * f w)) ≤
        δ * (m * ∑ x, f x ^ 2)) (S Z : Finset V) :
    (m * ∑ w ∈ Z, m * ∑ x ∈ S, H x w * gram b x w) ≤
      m * (∑ w ∈ Z, two m T S w) + δ * ∑ j, m * ∑ x, b j x ^ 2 := by
  let D := squareKernel m T
  have hD (x w : V) : 0 ≤ D x w :=
    mul_nonneg hm (Finset.sum_nonneg fun y _ => mul_nonneg (hT w y) (hT y x))
  have hpt (x w : V) : H x w * gram b x w ≤ D x w + (H x w - D x w) * gram b x w := by
    rw [sub_mul]
    linarith only [mul_le_of_le_one_right (hD x w) (hb x w)]
  have herr : (m * ∑ w ∈ Z, m * ∑ x ∈ S, (H x w - D x w) * gram b x w) ≤
      δ * ∑ j, m * ∑ x, b j x ^ 2 := by
    rw [gram_error m S Z (fun x w => H x w - D x w) b]
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => herror (b j) S Z).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hrow (w : V) :
      (m * ∑ x ∈ S, H x w * gram b x w) ≤
        two m T S w + m * ∑ x ∈ S, (H x w - D x w) * gram b x w := by
    rw [← sum_squareKernel, ← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x w) hm
  have ha := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Z) fun w _ => hrow w) hm
  rw [Finset.sum_add_distrib, mul_add] at ha
  exact ha.trans (add_le_add le_rfl herr)

end SarnakK.RobustSet
