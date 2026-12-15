module

public import SarnakK.FrequencyComparison

/-!
# Real Gram kernels for complex characters

A character contributes both a real and an imaginary square to the
quadratic form. Orthogonality of the smoothing weight is needed only
at distinct positions. On the diagonal its total integral suffices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype V]

def phase (z : Ω → V → ℂ) (ξ : Ω) (x y : V) : ℝ :=
  (z ξ x * conj (z ξ y)).re

omit [MeasurableSpace Ω] in
theorem phase_quad (z : Ω → V → ℂ) (ξ : Ω) (f : V → ℝ) :
    quad (phase z ξ) f =
      (∑ x, f x * (z ξ x).re) ^ 2 + (∑ x, f x * (z ξ x).im) ^ 2 := by
  simp only [quad, phase, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem phase_system (μ : Measure Ω) (z : Ω → V → ℂ)
    (hz : ∀ x, Measurable (fun ξ => z ξ x)) (hu : ∀ ξ x, ‖z ξ x‖ = 1) :
    PositiveSystem μ (phase z) := by
  constructor
  · intro x y
    have hx := hz x
    have hy := hz y
    apply Measurable.aestronglyMeasurable
    unfold phase
    fun_prop
  · intro ξ x y
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hu, hu, one_mul]
  · intro ξ f
    rw [phase_quad]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype V] in
theorem phase_diagonal (μ : Measure Ω) (z : Ω → V → ℂ) (hu : ∀ ξ x, ‖z ξ x‖ = 1)
    (w : Ω → ℝ) (x : V) :
    kernel μ (phase z) w x x = ∫ ξ, w ξ ∂μ := by
  have he (ξ : Ω) : phase z ξ x x = 1 := by
    unfold phase
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hu, one_pow]
  simp only [kernel, he, mul_one]

theorem character_comparison {m δ W C : ℝ} {ρ b w : Ω → ℝ}
    (z : Ω → V → ℂ) (hz : ∀ x, Measurable (fun ξ => z ξ x)) (hu : ∀ ξ x, ‖z ξ x‖ = 1)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hr : Integrable ρ μ) (hb : Integrable b μ) (hw : Integrable w μ)
    (hp : ∀ ξ, 0 ≤ ρ ξ) (hmain : ∀ ξ, 0 ≤ b ξ) (hwpos : ∀ ξ, 0 ≤ w ξ)
    (hle : ∀ ξ, ρ ξ ≤ b ξ + δ * w ξ) (hC : (∫ ξ, b ξ ∂μ) ≤ C)
    (hW : (∫ ξ, w ξ ∂μ) ≤ W)
    (ho : ∀ x y, x ≠ y → kernel μ (phase z) w x y = 0)
    (T : V → V → ℝ) (hT : ∀ x y, T x y ≤ kernel μ (phase z) ρ x y) :
    ∃ E : V → V → ℝ, (∀ x y, T x y ≤ C + E x y) ∧
      (∀ f : V → ℝ, |m * ∑ x, f x * RobustSet.step m E f x| ≤
        m * δ * W * (m * ∑ x, f x ^ 2)) := by
  refine frequency_comparison (phase_system μ z hz hu) hm hδ hr hb hw hp hmain hwpos
    hle hC ?_ ho T hT
  intro x
  rw [phase_diagonal μ z hu]
  exact hW

end SarnakK.Frequency
