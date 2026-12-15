module

public import SarnakK.CharacterComparison

/-!
# Opening and recombining the two prime labels

The label p multiplies the first position and q the second, although
the endpoints of an edge are (x,q) and (y,p). The two finite sums then
produce the squared modulus of a single prime sum.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {Ω V J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

def pairPhase (z : Ω → V → ℂ) (χ : Ω → J → ℂ) (x y : V) (p q : J) (ξ : Ω) : ℝ :=
  (z ξ x * χ ξ p * conj (z ξ y * χ ξ q)).re

def primeDensity (w : Ω → ℝ) (χ : Ω → J → ℂ) (ξ : Ω) : ℝ :=
  w ξ * ‖∑ p, χ ξ p‖ ^ 2

omit [MeasurableSpace Ω] in
theorem pair_sum (z : Ω → V → ℂ) (χ : Ω → J → ℂ) (x y : V) (ξ : Ω) :
    (∑ p, ∑ q, pairPhase z χ x y p q ξ) = ‖∑ p, χ ξ p‖ ^ 2 * phase z ξ x y := by
  have he : (∑ p, ∑ q, (z ξ x * χ ξ p * conj (z ξ y * χ ξ q))) =
      ((∑ p, χ ξ p) * conj (∑ q, χ ξ q)) * (z ξ x * conj (z ξ y)) := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    ring
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  have hr := congrArg Complex.re he
  simpa only [pairPhase, phase, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hr

theorem pair_integral (z : Ω → V → ℂ) (χ : Ω → J → ℂ) (w : Ω → ℝ) (x y : V)
    (hi : ∀ p q, Integrable (fun ξ => w ξ * pairPhase z χ x y p q ξ) μ) :
    (∑ p, ∑ q, ∫ ξ, w ξ * pairPhase z χ x y p q ξ ∂μ) =
      kernel μ (phase z) (primeDensity w χ) x y := by
  have he (ξ : Ω) : primeDensity w χ ξ * phase z ξ x y =
      ∑ p, ∑ q, w ξ * pairPhase z χ x y p q ξ := by
    simp only [← Finset.mul_sum, pair_sum, primeDensity, mul_assoc]
  unfold kernel
  simp_rw [he]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q)]

omit [MeasurableSpace Ω] in
theorem prime_density_bound (χ : Ω → J → ℂ) (w b : Ω → ℝ)
    {e : ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (h : ∀ ξ, ‖∑ p, χ ξ p‖ ≤ b ξ + e) (ξ : Ω) :
    primeDensity w χ ξ ≤ 2 * w ξ * b ξ ^ 2 + 2 * e ^ 2 * w ξ := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h ξ) 2
  have hh : ‖∑ p, χ ξ p‖ ^ 2 ≤ 2 * b ξ ^ 2 + 2 * e ^ 2 := by
    linarith only [hs, sq_nonneg (b ξ - e)]
  exact (mul_le_mul_of_nonneg_left hh (hw ξ)).trans_eq (by ring)

end SarnakK.Frequency
