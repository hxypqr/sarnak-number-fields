module

public import Mathlib

/-!
# Weighted energy of overlapping tests

Index a test by its centre and prime label together. On the finite union
of their supports first eliminate the bounded arithmetic sign. Expand
the square over ordered pairs before taking absolute values, so that
each overlap still carries its full complex cancellation.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators ComplexConjugate

variable {α X : Type} [Fintype α] [Fintype X]

/-- Only the first moment of the nonnegative weight is paid. The
estimate includes empty support and weights of zero total mass. -/
theorem overlap_cauchy (ν : X → ℝ) (u w : X → ℂ)
    (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ x, (ν x : ℂ) * u x * w x‖ ^ 2 ≤
      (∑ x, ν x) * ∑ x, ν x * ‖w x‖ ^ 2 := by
  have hs (x : X) : Real.sqrt (ν x) ^ 2 = ν x := Real.sq_sqrt (hν x)
  have ht : ‖∑ x, (ν x : ℂ) * u x * w x‖ ≤
      ∑ x, Real.sqrt (ν x) * (Real.sqrt (ν x) * ‖w x‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν x),
      ← mul_assoc (Real.sqrt (ν x)), ← sq, hs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hν x) (hu x)) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  simpa only [mul_pow, hs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (ν x))
      (fun x => Real.sqrt (ν x) * ‖w x‖)

/-- Exact ordered-pair expansion, also valid for signed weights. -/
theorem overlap_expansion (ν : X → ℝ) (v : α → X → ℂ) :
    ((∑ x, ν x * ‖∑ a, v a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ x, (ν x : ℂ) * (v a x * conj (v b x)) := by
  have hterm (x : X) :
      ((ν x * ‖∑ a, v a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, (ν x : ℂ) * (v a x * conj (v b x)) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [Complex.ofReal_sum]
  simp only [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]

theorem overlap_energy (ν : X → ℝ) (u : X → ℂ) (v : α → X → ℂ)
    (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ x, (ν x : ℂ) * u x * (∑ a, v a x)‖ ^ 2 ≤
      (∑ x, ν x) * ∑ a, ∑ b, ‖∑ x, (ν x : ℂ) * (v a x * conj (v b x))‖ := by
  refine (overlap_cauchy ν u (fun x => ∑ a, v a x) hν hu).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => hν x)
  have hpos : 0 ≤ ∑ x, ν x * ‖∑ a, v a x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
  calc
    _ = ‖((∑ x, ν x * ‖∑ a, v a x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    _ ≤ _ := by
      rw [overlap_expansion]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

end SarnakK
