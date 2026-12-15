module

public import SarnakK.Twist

/-!
# Quantitative replacement of the prime variable

On a finite residue ring we first compare two vertical weights in U^k.
Then we approximate the model in normalized L¹ by a Fourier sum. Each
character is absorbed into two slopes. The coefficient mass is allowed
to depend on the chosen approximation. All weights and errors are explicit.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped BigOperators Classical

variable {ι J R : Type} [CommRing R] [Fintype R]

def residueMean (s : Finset ι) (a : ι → R) (w : ι → R → ℂ) (P : R → ℂ) : ℂ :=
  𝔼 z : R × R, P z.2 * ∏ i ∈ s, w i (slopeForm (a i) z)

lemma residueMean_sub (s : Finset ι) (a : ι → R) (w : ι → R → ℂ) (P M : R → ℂ) :
    residueMean s a w P - residueMean s a w M = residueMean s a w (fun x => P x - M x) := by
  simp only [residueMean, sub_mul, Finset.expect_sub_distrib]

lemma residueMean_l1 (s : Finset ι) (a : ι → R) (w : ι → R → ℂ)
    (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) (P : R → ℂ) :
    ‖residueMean s a w P‖ ≤ 𝔼 x, ‖P x‖ := by
  calc
    _ ≤ 𝔼 z : R × R, ‖P z.2 * ∏ i ∈ s, w i (slopeForm (a i) z)‖ := by
      rw [residueMean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ 𝔼 z : R × R, ‖P z.2‖ := by
      refine Finset.expect_le_expect (fun z _ => ?_)
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun i hi => hw i hi _))
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      exact Fintype.expect_const (ι := R) (𝔼 x, ‖P x‖)

lemma residueMean_fourier (s : Finset ι) (a : ι → R) (w : ι → R → ℂ)
    (T : Finset J) (c : J → ℂ) (χ : J → R → ℂ) :
    residueMean s a w (fun x => ∑ l ∈ T, c l * χ l x) =
      ∑ l ∈ T, c l * residueMean s a w (χ l) := by
  simp only [residueMean, Finset.sum_mul, mul_assoc, Finset.mul_expect]
  rw [Finset.expect_sum_comm]

/-- k forms in total, with k ≥ 2. The required order for the distinguished
word is any r = n+2 ≥ k-1. Neither vertical weight needs to be 1-bounded. -/
theorem prime_model_bound (s : Finset ι) (j : ι) (hj : j ∈ s) (hs : (s.erase j).Nonempty)
    (a : ι → R) (ha : ∀ i ∈ s.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1)
    (P M : R → ℂ) (n : ℕ) (hn : (s.erase j).card ≤ n + 2)
    (T : Finset J) (c : J → ℂ) (χ : J → R → ℂ)
    (hχ : ∀ l ∈ T, ∀ x y, χ l (x+y) = χ l x * χ l y)
    (hu : ∀ l ∈ T, ∀ x, ‖χ l x‖ = 1)
    {ε η δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hP : gowersPower (s.card - 1) (fun x => P x - M x) ≤ ε ^ (2 ^ s.card))
    (hM : (𝔼 x, ‖M x - ∑ l ∈ T, c l * χ l x‖) ≤ η)
    (hword : gowersPower (n+1) (w j) ≤ δ ^ (2 ^ (n+2))) :
    ‖residueMean s a w P‖ ≤ ε + η + (∑ l ∈ T, ‖c l‖) * δ := by
  let A (x : R) := ∑ l ∈ T, c l * χ l x
  have h₁ : ‖residueMean s a w P - residueMean s a w M‖ ≤ ε := by
    rw [residueMean_sub]
    by_contra! h
    exact (pow_lt_pow_left₀ h hε (by positivity : (2 : ℕ) ^ s.card ≠ 0)).not_ge
      ((vertical_von_neumann s ⟨j, hj⟩ a _ w hw).trans hP)
  have h₂ : ‖residueMean s a w M - residueMean s a w A‖ ≤ η := by
    rw [residueMean_sub]
    exact (residueMean_l1 s a w hw _).trans hM
  have hc (l : J) (hl : l ∈ T) : ‖residueMean s a w (χ l)‖ ≤ δ := by
    have ht := twisted_slope_von_neumann (s.erase j) hs (a j) a ha (χ l) (hχ l hl)
      (hu l hl) (w j) w (fun i hi => hw i (Finset.mem_of_mem_erase hi)) n hn
    have he (z : R × R) :
        χ l z.2 * w j (slopeForm (a j) z) * (∏ i ∈ s.erase j, w i (slopeForm (a i) z)) =
          χ l z.2 * ∏ i ∈ s, w i (slopeForm (a i) z) := by
      rw [mul_assoc, Finset.mul_prod_erase s (fun i => w i (slopeForm (a i) z)) hj]
    simp only [he] at ht
    by_contra! h
    exact (pow_lt_pow_left₀ h hδ (by positivity : (2 : ℕ) ^ (n+2) ≠ 0)).not_ge (ht.trans hword)
  have h₃ : ‖residueMean s a w A‖ ≤ (∑ l ∈ T, ‖c l‖) * δ := by
    unfold A
    rw [residueMean_fourier, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc l hl) (norm_nonneg _)
  have ht := norm_sub_le (residueMean s a w P - residueMean s a w M)
    (residueMean s a w A - residueMean s a w M)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (residueMean s a w A)] at ht
  have ht' := norm_add_le (residueMean s a w P - residueMean s a w A) (residueMean s a w A)
  rw [sub_add_cancel] at ht'
  linarith only [h₁, h₂, h₃, ht, ht']

end SarnakK
