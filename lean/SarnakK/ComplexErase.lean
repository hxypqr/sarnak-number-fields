module

public import SarnakK.Erase

/-!
# Deleting residue marks with growing bounds and complex tests

The upper and lower auxiliary bands can be treated one band at a time.
On freezing a disjoint band, its nonnegative density is part of the site
mass. The row estimate needs only two lattice counts, one unmarked and
one with an additional residue condition. The dictionary choice can still
depend on both bands. The row bound is allowed to grow with the scale.
-/

@[expose] public section
namespace SarnakK
open Filter Topology
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

/-- No individual bound on a site mass is required. In particular it may
already include a different divisibility weight. -/
theorem marked_row_bound {Y A : Type} [Fintype Y] (s : Finset A) (r : A → Y)
    (b : A → ℂ) (u : A → ℝ) (hb : ∀ t ∈ s, ‖b t‖ ≤ u t)
    (x : Y) {M L : ℝ} (hm : ∑ t ∈ s, u t ≤ M)
    (hl : (Fintype.card Y : ℝ) * ∑ t ∈ s.filter (fun t => x = r t), u t ≤ L) :
    ‖∑ t ∈ s, (mark (r t) x : ℂ) * b t‖ ≤ L + M := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ s, ((if x = r t then (Fintype.card Y : ℝ) * u t else 0) + u t) := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mark]
      by_cases h : x = r t
      · rw [ite_eq_left h, ite_eq_left h]
        have hcard : |(Fintype.card Y : ℝ) - 1| ≤ (Fintype.card Y : ℝ) + 1 := by
          simpa using (abs_sub (Fintype.card Y : ℝ) 1)
        rw [← add_one_mul]
        exact mul_le_mul hcard (hb t ht) (norm_nonneg _) (by positivity)
      · simpa [h] using hb t ht
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      exact add_le_add hl hm

theorem marked_row_centered {Y A : Type} [Fintype Y] (s : Finset A)
    (r : A → Y) (b : A → ℂ) :
    (∑ x : Y, ∑ t ∈ s, (mark (r t) x : ℂ) * b t) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, mark_centered,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

theorem erase_complex_bound (a : J → ∀ i, Z i → ℂ)
    (hc : ∀ j i, ∑ x, a j i x = 0) {B : ℝ} (hB : 0 < B)
    (hb : ∀ j i x, ‖a j i x‖ ≤ B) (pick : (∀ i, Z i) → J)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε ^ 2 / 8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε ^ 2 / 8 * Fintype.card I)) :
    (𝔼 z : (∀ i, Z i), ‖∑ i, a (pick z) i (z i)‖) / (Fintype.card I : ℝ) ≤
      4 * B * ε := by
  let f (j : J) (i : I) (x : Z i) := (a j i x).re / B
  let g (j : J) (i : I) (x : Z i) := (a j i x).im / B
  have h₁ := erase_small_dictionary f (fun j i => by
      simp only [f, ← Finset.sum_div, ← Complex.re_sum, hc, Complex.zero_re, zero_div])
    (fun j i x => by
      unfold f
      rw [abs_div, abs_of_pos hB, div_le_one hB]
      exact (Complex.abs_re_le_norm _).trans (hb j i x))
    pick he he' hsize hlarge
  have h₂ := erase_small_dictionary g (fun j i => by
      simp only [g, ← Finset.sum_div, ← Complex.im_sum, hc, Complex.zero_im, zero_div])
    (fun j i x => by
      unfold g
      rw [abs_div, abs_of_pos hB, div_le_one hB]
      exact (Complex.abs_im_le_norm _).trans (hb j i x))
    pick he he' hsize hlarge
  have hp (z : ∀ i, Z i) :
      ‖∑ i, a (pick z) i (z i)‖ ≤
        B * (|∑ i, f (pick z) i (z i)| + |∑ i, g (pick z) i (z i)|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp only [f, g, ← Finset.sum_div, abs_div, abs_of_pos hB, Complex.re_sum, Complex.im_sum,
      ← add_div, mul_div_cancel₀ _ hB.ne']
  refine (div_le_div_of_nonneg_right
    (Finset.expect_le_expect (fun z _ => hp z)) (by positivity : (0 : ℝ) ≤ Fintype.card I)).trans ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib, mul_div_assoc, add_div]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB.le).trans_eq (by ring)

/-- This covers subpower row bounds and polynomial dictionaries on a
polynomially large band, and fixed bounds with a subexponential dictionary.
The cubic sufficient condition comes from an elementary exponential bound. -/
theorem erase_complex_tendsto {P D : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Fintype (D n)]
    {Y : ∀ n, P n → Type} [∀ n i, Fintype (Y n i)]
    (a : ∀ n, D n → ∀ i, Y n i → ℂ) (hc : ∀ n j i, ∑ x, a n j i x = 0)
    (B : ℕ → ℝ) (hB : ∀ n, 1 ≤ B n) (hb : ∀ n j i x, ‖a n j i x‖ ≤ B n)
    (pick : ∀ n, (∀ i, Y n i) → D n)
    (hp : Tendsto (fun n => (Fintype.card (P n) : ℝ) / (B n)^3) atTop atTop)
    (hd : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      (Fintype.card (D n) : ℝ) ≤ Real.exp (d * (Fintype.card (P n) : ℝ) / (B n)^2)) :
    Tendsto (fun n => (𝔼 z : (∀ i, Y n i), ‖∑ i, a n (pick n z) i (z i)‖) /
      (Fintype.card (P n) : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let t := min (δ / 8) 1
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [hd (t^2 / 8) (by positivity),
    hp.eventually (eventually_ge_atTop (2 / (t^3 / 8)))] with n hs hm
  have hpos : 0 < B n := zero_lt_one.trans_le (hB n)
  have he := div_pos ht hpos
  have he' : t / B n ≤ 1 := (div_le_one hpos).mpr ((min_le_right _ _).trans (hB n))
  have hs' : (Fintype.card (D n) : ℝ) ≤ Real.exp ((t/B n)^2 / 8 * Fintype.card (P n)) := by
    rw [show (t/B n)^2 / 8 * (Fintype.card (P n) : ℝ) =
      t^2 / 8 * (Fintype.card (P n) : ℝ) / (B n)^2 by ring]
    exact hs
  have hm' : 2 ≤ t/B n * ((t/B n)^2 / 8 * Fintype.card (P n)) := by
    refine ((div_le_iff₀ (by positivity : 0 < t^3 / 8)).mp hm).trans_eq ?_
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (Finset.expect_nonneg (fun _ _ => norm_nonneg _)) (by positivity))]
  refine (erase_complex_bound (a n) (hc n) hpos (hb n) (pick n) he he' hs' hm').trans_lt ?_
  rw [mul_assoc, mul_div_cancel₀ _ hpos.ne']
  linarith [show t ≤ δ/8 from min_le_left _ _]

end SarnakK
