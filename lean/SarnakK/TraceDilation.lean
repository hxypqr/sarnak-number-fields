module

public import SarnakK.TraceSquare

/-!
# Exact disintegration of the quadratic trace error

Each prime uses the pullback of the same upper window. The square on
the source involves subtraction because the predictor changes sign.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory PrimeTransfer
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.marked_square (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R (U : Filter ℕ) atTop)
    {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (hν : TimedSamples e ((timeMul e p) ⁻¹' Ω) R (U : Filter ℕ) ν)
    (F : Y → ℝ) (hf : Measurable F) :
    (∫ y, markBase e p (timedData K y) * (F y + clipped μ 0 y)^2 ∂μ) =
      ∫ z, (F (timedDilate e p z) - prediction ν 0 z)^2 ∂ν := by
  obtain ⟨hp₀,hp'⟩ := prime_sign hp
  calc
    _ = ∫ y, markBase e p (timedData K y) * (F y + prediction μ 0 y)^2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [clipped_ae μ 0] with y hy
      rw [hy, show ((0 : 𝓞 K) : K) = 0 from rfl]
    _ = _ := by
      rw [h.marked_integral hΩ hR hp₀ hν (fun y => (F y + prediction μ 0 y)^2)
        ((hf.add (prediction_measurable μ 0)).pow_const 2)]
      refine integral_congr_ae ?_
      filter_upwards [h.prediction_dilate hΩ hR hp₀ hν 0] with z hz
      simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,zero_div,hp',neg_one_mul] at hz
      rw [hz,sub_eq_add_neg]

theorem traceSquare_row_integrable (e : Coordinates K) (μ : Measure Y) [IsFiniteMeasure μ]
    (p : 𝓞 K) (F : Y → ℝ) (hf : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    Integrable (fun y => markBase e p (timedData K y) * (F y + clipped μ 0 y)^2) μ := by
  have hm := (measurable_markBase e p).comp (measurable_timedData K)
  refine (integrable_const (μ := μ) (4 : ℝ)).mono'
    (hm.mul ((hf.add (clipped_measurable μ 0)).pow_const 2)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (markBase_nonneg _ _ _) (sq_nonneg _))]
  refine (mul_le_of_le_one_left (sq_nonneg _) (markBase_le_one _ _ _)).trans ?_
  have h₁ : |F y + clipped μ 0 y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [hb y,clipped_bound μ 0 y])
  simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h₁ 2

def sourceSquare (e : Coordinates K) (p : 𝓞 K) (ν : Measure Y) (F : Y → ℝ) : ℝ :=
  ∫ z, (F (timedDilate e p z) - prediction ν 0 z)^2 ∂ν

set_option maxHeartbeats 1000000 in
theorem TimedSamples.traceSquare_integral (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R (U : Filter ℕ) atTop)
    (T : Finset (𝓞 K)) (hp : ∀ p ∈ T, Prime (Ideal.span {p}))
    (ξ : ↥T → FiniteMeasure Y)
    (hξ : ∀ i : ↥T, TimedSamples e ((timeMul e i.val) ⁻¹' Ω) R (U : Filter ℕ) (ξ i : Measure Y))
    (F : Y → ℝ) (hf : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    (∫ y, traceSquare e T μ F y ∂μ) =
      𝔼 i : ↥T, (Ideal.absNorm (Ideal.span ({i.val} : Set (𝓞 K))) : ℝ) *
        sourceSquare e i.val (ξ i) F := by
  let d (i : ↥T) := (Ideal.absNorm (Ideal.span ({i.val} : Set (𝓞 K))) : ℝ)
  let g (i : ↥T) (y : Y) := d i * (markBase e i.val (timedData K y) * (F y + clipped μ 0 y)^2)
  have hi (i : ↥T) : Integrable (g i) μ :=
    (traceSquare_row_integrable e μ i.val F hf hb).const_mul _
  have he (y : Y) : traceSquare e T μ F y = 𝔼 i : ↥T, g i y := by
    unfold traceSquare traceWeight
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      div_mul_eq_mul_div,Finset.sum_mul]
    exact congrArg (fun v : ℝ => v / Fintype.card ↥T)
      (Finset.sum_congr rfl fun i _ => mul_assoc (d i) _ _)
  simp_rw [he]
  rw [integral_rows g hi]
  refine Finset.expect_congr rfl fun i _ => ?_
  unfold g sourceSquare
  rw [integral_const_mul,h.marked_square hΩ hR (hp _ i.property) (hξ i) F hf]

end SarnakK.OrdinaryLaw
