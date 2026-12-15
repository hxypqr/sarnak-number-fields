module

public import SarnakK.FrequencyDegree

/-!
# Averaging frequency kernels

In the sum over frequencies the constant term occurs once. The
quadratic error occurs once per frequency. Dividing by the number
of frequencies therefore reduces only the constant contribution.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open SarnakK.RobustSet
open scoped BigOperators

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] [Nonempty I]

theorem mean_kernel_degree {m C ε t : ℝ} (hm : 0 < m)
    (T : V → V → ℝ) (F : I → V → V → ℝ)
    (ht : ∀ x, t ≤ m * ∑ y, T x y)
    (hdom : ∀ x y, (Fintype.card I : ℝ) * T x y ≤ C + ∑ i, F i x y)
    (herr : ∀ i, ∀ f : V → ℝ, |m * ∑ x, f x * RobustSet.step m (F i) f x| ≤
      ε * (m * ∑ x, f x ^ 2)) :
    t ≤ ε + (C / Fintype.card I) * (m * Fintype.card V) := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let A (x y : V) := (∑ i, F i x y) / (Fintype.card I : ℝ)
  refine min_le_mean_bound hm T A ht ?_ ?_
  · intro x y
    unfold A
    rw [← add_div, le_div_iff₀ hn, mul_comm]
    exact hdom x y
  · intro f
    have hstep (x : V) : step m A f x =
        (∑ i, step m (F i) f x) / (Fintype.card I : ℝ) := by
      simp only [step, A, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsum : (m * ∑ x, f x * step m A f x) =
        (∑ i, m * ∑ x, f x * step m (F i) f x) / (Fintype.card I : ℝ) := by
      simp only [hstep, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => herr i f)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card I : ℝ)]

end SarnakK.Frequency
