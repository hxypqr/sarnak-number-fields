module

public import SarnakK.VonNeumann

/-!
# Replacing a product on a common marked sample

All factors are evaluated with the same prime and the same shift. Only
the error terms are bounded separately, preserving cancellation of the
inner average of the fitted product.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators

private lemma fit_avg_norm {Y : Type} [Fintype Y] (f : Y → ℂ) :
    ‖𝔼 y, f y‖ ≤ 𝔼 y, ‖f y‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private lemma fit_prod_error {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ k, |f k| ≤ 1) (hg : ∀ k, |g k| ≤ 1) :
    |(∏ k ∈ s, f k) - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hp : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    rw [show f k * (∏ j ∈ s, f j) - g k * (∏ j ∈ s, g j) =
      (f k - g k) * (∏ j ∈ s, f j) + g k * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg k)).trans ih)

theorem product_fit_bound {ι Z I X : Type} [Fintype Z] [Fintype I] [Fintype X]
    (s : Finset ι) (K : Z → I → X → ℝ) (u : I → ℂ) (F G : Z → I → X → ι → ℝ)
    (hk : ∀ z i x, 0 ≤ K z i x) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hf : ∀ z i x k, |F z i x k| ≤ 1) (hg : ∀ z i x k, |G z i x k| ≤ 1) :
    ‖𝔼 z, 𝔼 i, 𝔼 x, (K z i x : ℂ) * (u i * ∏ k ∈ s, (F z i x k : ℂ))‖ ≤
      (𝔼 z, ‖𝔼 i, 𝔼 x, (K z i x : ℂ) * (u i * ∏ k ∈ s, (G z i x k : ℂ))‖) +
      (𝔼 z, 𝔼 i, 𝔼 x, K z i x * ∑ k ∈ s, |F z i x k - G z i x k|) := by
  refine (fit_avg_norm _).trans ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => ?_
  let P (H : Z → I → X → ι → ℝ) := 𝔼 i, 𝔼 x,
    (K z i x : ℂ) * (u i * ∏ k ∈ s, (H z i x k : ℂ))
  have h := norm_add_le (P G) (P F - P G)
  rw [show P G + (P F - P G) = P F by abel] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold P
  simp only [← Finset.expect_sub_distrib]
  refine (fit_avg_norm _).trans (Finset.expect_le_expect fun i _ => ?_)
  refine (fit_avg_norm _).trans (Finset.expect_le_expect fun x _ => ?_)
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, ← Complex.ofReal_prod,
    ← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hk z i x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans
      (fit_prod_error s _ _ (hf z i x) (hg z i x))) (hk z i x)

end SarnakK
