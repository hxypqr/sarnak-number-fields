module

public import SarnakK.SecondVertical

/-!
# Prime replacement by domination

Take the word order at least the number of slopes. Squaring against
a nonnegative majorant eliminates the entire vertical amplitude.
Differencing the horizontal starts leaves the same list of slopes.
The model is bounded at each fixed sieve level, so one extra direction
handles it without smoothing its boundary.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators Classical ComplexConjugate

theorem dominated_column_sq {R : Type} [Fintype R] (b T : R → ℂ) (P : R → ℝ)
    (hb : ∀ p, ‖b p‖ ≤ P p) :
    ‖𝔼 p, b p * T p‖ ^ 2 ≤ (𝔼 p, P p) * (𝔼 p, P p * ‖T p‖ ^ 2) := by
  have hp (x : R) := (norm_nonneg _).trans (hb x)
  have h₁ : ‖𝔼 p, b p * T p‖ ≤ 𝔼 p, P p * ‖T p‖ := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  have hs (p : R) : Real.sqrt (P p) ^ 2 = P p := Real.sq_sqrt (hp p)
  have he (p : R) : Real.sqrt (P p) * (Real.sqrt (P p) * ‖T p‖) = P p * ‖T p‖ := by
    rw [← mul_assoc, ← sq, hs]
  simpa only [he, mul_pow, hs] using Finset.expect_mul_sq_le_sq_mul_sq
    Finset.univ (fun p => Real.sqrt (P p)) (fun p => Real.sqrt (P p) * ‖T p‖)

variable {G R ι : Type} [AddCommGroup G] [CommRing R] [Fintype R]

/-- The bound C can grow with the sieve level. No regularity of b is needed. -/
theorem prime_majorant_sq {A B : Finset G} {ρ : G →+ R} (hA : PreservesDiff A ρ) (hB : PreservesDiff B ρ)
    (t : Finset ι) (ht : 2 ≤ t.card) (j : ι) (hj : j ∈ t)
    (a : ι → R) (ha : ∀ i ∈ t.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (b : R → ℂ) (P M : R → ℝ) (hb : ∀ x, ‖b x‖ ≤ P x)
    {C : ℝ} (hC : 0 < C) (hM : ∀ x, |M x| ≤ C)
    (g : G → ℝ) (hP : (fun x => ((P x - M x : ℝ) : ℂ)) = extendZero A ρ (fun x => (g x : ℂ)))
    (n : ℕ) (hn : t.card ≤ n+2) (f : G → ℝ) (ξ : G → ℂ)
    (hξ : ∀ x y, ξ (x+y) = ξ x * ξ y) (huξ : ∀ x, ‖ξ x‖ = 1)
    (hword : w j = extendZero B ρ (fun x => ξ x * (f x : ℂ))) :
    ‖residueMean t a w b‖ ^ 2 ≤ (𝔼 x, P x) *
      (boxUniformity A t.card g + C * boxUniformity B (n+2) f) := by
  rw [residueMean_eq_column]
  refine (dominated_column_sq b _ P hb).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.expect_nonneg fun p _ => (norm_nonneg _).trans (hb p)))
  refine (vertical_second_replacement hA t ht a w hw P M g hP).trans
    (add_le_add le_rfl ?_)
  let V (p : R) := (M p : ℂ) * conj (columnMean t a w p)
  have hV (p : R) : ‖V p‖ ≤ C := by
    simp only [V, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (columnMean_le_one t a w hw p)).trans (hM p)
  have h := bounded_vertical_word hB t j hj a ha w hw V hC hV n hn f ξ hξ huξ hword
  unfold V at h
  rw [residueMean_column_sq, Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end SarnakK
