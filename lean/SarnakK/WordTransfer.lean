module

public import SarnakK.ShortTransfer

/-!
# Passing from a marked exterior test to an unweighted dictionary word

For a given word the inverse theorem supplies one bounded test whenever
the uniformity norm exceeds a fixed threshold. The same test is used
for the deletion discrepancy, the exterior correlation and the fitting
error. The weight need only be nonnegative, and its mass stays explicit.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators

/-- Cauchy–Schwarz for a weighted error on one box, including zero mass. -/
theorem marked_fit_bound {G : Type} (B : Finset G) (u ν : G → ℝ) (ψ : G → ℂ)
    (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖ψ x‖ ≤ 1) :
    ‖𝔼 x ∈ B, (ν x : ℂ) * ((u x : ℂ) * ψ x)‖ ≤
      Real.sqrt (𝔼 x ∈ B, ν x) * Real.sqrt (𝔼 x ∈ B, ν x * u x ^ 2) := by
  calc
    _ ≤ 𝔼 x ∈ B, ‖(ν x : ℂ) * ((u x : ℂ) * ψ x)‖ := by
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
        Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ 𝔼 x ∈ B, ν x * |u x| := by
      refine Finset.expect_le_expect fun x _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hν x)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (hu x)) (hν x)
    _ ≤ _ := by
      have ha (x : G) : Real.sqrt (ν x) ^ 2 = ν x := Real.sq_sqrt (hν x)
      have hb (x : G) : Real.sqrt (ν x) * (Real.sqrt (ν x) * |u x|) = ν x * |u x| := by
        rw [← mul_assoc, ← sq, ha]
      have h := Finset.expect_mul_sq_le_sq_mul_sq B (fun x => Real.sqrt (ν x))
        (fun x => Real.sqrt (ν x) * |u x|)
      simp only [hb, mul_pow, ha, sq_abs] at h
      have hmass : 0 ≤ 𝔼 x ∈ B, ν x := Finset.expect_nonneg fun x _ => hν x
      have he : 0 ≤ 𝔼 x ∈ B, ν x * |u x| :=
        Finset.expect_nonneg fun x _ => mul_nonneg (hν x) (abs_nonneg _)
      simpa only [Real.sqrt_sq he, Real.sqrt_mul hmass] using Real.sqrt_le_sqrt h

/-- Pointwise form of the word estimate in the final cutoff argument.
The hypothesis on ψ records only the conclusion of inverse detection
for this particular word. -/
theorem marked_word_bound {G : Type} [AddCommGroup G] (B : Finset G) (s : ℕ)
    (f F ν : G → ℝ) (ψ : G → ℂ) (hf : ∀ x, |f x| ≤ 1) (hν : ∀ x, 0 ≤ ν x)
    (hu : ∀ x, ‖ψ x‖ ≤ 1) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hdet : η ≤ boxUniformity B s f → δ ≤ ‖𝔼 x ∈ B, (f x : ℂ) * ψ x‖) :
    boxUniformity B s f ≤ η +
      (‖𝔼 x ∈ B, ((ν x - 1 : ℝ) : ℂ) * ((f x : ℂ) * ψ x)‖ +
        ‖𝔼 x ∈ B, (ν x : ℂ) * ((F x : ℂ) * ψ x)‖ +
        Real.sqrt (𝔼 x ∈ B, ν x) * Real.sqrt (𝔼 x ∈ B, ν x * (f x + F x) ^ 2)) / δ := by
  by_cases hbig : η ≤ boxUniformity B s f
  · refine ((le_abs_self _).trans (boxUniformity_abs_le_one B s f hf)).trans
      (le_trans ?_ (le_add_of_nonneg_left hη.le))
    refine (one_le_div₀ hδ).mpr ((hdet hbig).trans ?_)
    let D (x : G) := ((ν x - 1 : ℝ) : ℂ) * ((f x : ℂ) * ψ x)
    let T (x : G) := (ν x : ℂ) * ((F x : ℂ) * ψ x)
    let E (x : G) := (ν x : ℂ) * (((f x + F x : ℝ) : ℂ) * ψ x)
    have heq : (𝔼 x ∈ B, (f x : ℂ) * ψ x) =
        (𝔼 x ∈ B, E x) - ((𝔼 x ∈ B, D x) + (𝔼 x ∈ B, T x)) := by
      rw [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      simp only [E, D, T, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add]
      ring
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add (norm_add_le _ _)
      (marked_fit_bound B (fun x => f x + F x) ν ψ hν hu)
  · exact (not_le.mp hbig).le.trans (le_add_of_nonneg_right (by positivity))

end SarnakK
