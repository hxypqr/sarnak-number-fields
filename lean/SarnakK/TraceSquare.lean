module

public import SarnakK.TraceNormalization
public import SarnakK.TraceLoss

/-!
# From mean square under the prime marks to the one-site loss

All bounds use the mass of the mark, which is exactly one. No
pointwise bound uniform in the prime scale is needed for the mark.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField Classical

theorem mark_square_loss {X : Type} [MeasurableSpace X] {μ : Measure X}
    (w a : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h : (∫ x, w x ∂μ) = 1)
    (ha : Measurable a) (hb : ∀ x, |a x| ≤ 2) :
    Integrable (fun x => w x * (a x ^ 2 + |a x|)) μ ∧
    (∫ x, w x * (a x ^ 2 + |a x|) ∂μ) ≤
      (∫ x, w x * a x ^ 2 ∂μ) + Real.sqrt (∫ x, w x * a x ^ 2 ∂μ) := by
  have hi : Integrable w μ := by
    by_contra hn
    rw [integral_undef hn] at h
    exact zero_ne_one h
  have h₁ : Integrable (fun x => w x * |a x|) μ := by
    refine (hi.mul_const 2).mono' (hi.aestronglyMeasurable.mul (continuous_abs.measurable.comp ha).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hw x) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x) (hw x)
  have h₂ : Integrable (fun x => w x * a x ^ 2) μ := by
    refine (hi.mul_const 4).mono' (hi.aestronglyMeasurable.mul (ha.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hw x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hb x, sq_abs (a x), abs_nonneg (a x)]) (hw x)
  simp only [mul_add]
  refine ⟨h₂.add h₁, ?_⟩
  rw [integral_add h₂ h₁]
  refine add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_)
  let t := ∫ x, w x * |a x| ∂μ
  have hpos : 0 ≤ ∫ x, (w x * a x ^ 2 + w x * t ^ 2) - w x * |a x| * (2*t) ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ w x * a x ^ 2 + w x * t ^ 2 - w x * |a x| * (2*t)
    have hs := mul_nonneg (hw x) (sq_nonneg (|a x| - t))
    rw [sub_sq,sq_abs] at hs
    linarith only [hs]
  have hsum : Integrable (fun x => w x * a x ^ 2 + w x * t ^ 2) μ :=
    h₂.add (hi.mul_const (t^2))
  rw [integral_sub hsum (h₁.mul_const (2*t)),
    integral_add h₂ (hi.mul_const (t^2)), integral_mul_const, integral_mul_const,h] at hpos
  unfold t at hpos
  linarith only [hpos]

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

def traceSquare (e : Coordinates K) (T : Finset (𝓞 K)) (ν : Measure Y)
    (F : Y → ℝ) (y : Y) : ℝ :=
  traceWeight e T y * (F y + clipped ν 0 y)^2

theorem traceLoss_of_square {e : Coordinates K} {T : Finset (𝓞 K)} {μ ν : Measure Y}
    {F : Y → ℝ} (hm : (∫ y, traceWeight e T y ∂μ) = 1)
    (hf : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    Integrable (traceLoss e T ν F) μ ∧
    (∫ y, traceLoss e T ν F y ∂μ) ≤
      (∫ y, traceSquare e T ν F y ∂μ) + Real.sqrt (∫ y, traceSquare e T ν F y ∂μ) := by
  refine mark_square_loss (traceWeight e T) (fun y => F y + clipped ν 0 y)
    (traceWeight_nonneg _ _) hm (hf.add (clipped_measurable _ _)) ?_
  intro y
  exact (abs_add_le _ _).trans (by linarith [hb y, clipped_bound ν 0 y])

end SarnakK.OrdinaryLaw
