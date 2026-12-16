module

public import SarnakK.RowBridgeMark
public import SarnakK.LiftPredictions
public import SarnakK.FiniteMixture

/-!
# Separating the prime marks in a weighted observation error
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
open PrimeTransfer
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {W C : TimedOrbit K → ℝ} {B : ℝ}

def topRowError (e : Coordinates K) (p : 𝓞 K) (W C : Y → ℝ) (ν : Measure Y) (y : Y) : ℝ :=
  markBase e p (timedData K y) * (W y * (C y - prediction ν 0 y)^2)

theorem topRowError_integrable (e : Coordinates K) (p : 𝓞 K)
    (hw : Measurable W) (hw₀ : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    (hc : Measurable C) (hu : ∀ y, |C y| ≤ 1) :
    Integrable (topRowError e p W C ν) ν := by
  have hm := ((measurable_markBase e p).comp (measurable_timedData K)).mul
    (hw.mul ((hc.sub (prediction_measurable ν 0)).pow_const 2))
  refine (integrable_const (μ := ν) (B * (2 : ℝ)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [prediction_bound ν 0] with y hy
  have hn : 0 ≤ W y * (C y - prediction ν 0 y)^2 := mul_nonneg (hw₀ y) (sq_nonneg _)
  rw [topRowError,Real.norm_of_nonneg (mul_nonneg (markBase_nonneg _ _ _) hn)]
  refine (mul_le_of_le_one_left hn (markBase_le_one _ _ _)).trans ?_
  refine mul_le_mul (hB y) ?_ (sq_nonneg _) ((hw₀ y).trans (hB y))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (by linarith only [hy,hu y])) 2

theorem markedError_integral (e : Coordinates K) (T : Finset (𝓞 K))
    (hw : Measurable W) (hw₀ : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    (hc : Measurable C) (hu : ∀ y, |C y| ≤ 1) :
    Integrable (markedError e T W C (prediction ν 0)) ν ∧
    (∫ y, markedError e T W C (prediction ν 0) y ∂ν) =
      𝔼 i : ↥T, (Ideal.absNorm (principalRow T i) : ℝ) *
        ∫ y, topRowError e i.val W C ν y ∂ν := by
  let g (i : ↥T) (y : Y) :=
    (Ideal.absNorm (principalRow T i) : ℝ) * topRowError e i.val W C ν y
  have hi (i : ↥T) : Integrable (g i) ν :=
    (topRowError_integrable e i.val hw hw₀ hB hc hu).const_mul _
  have he : markedError e T W C (prediction ν 0) = (fun y => 𝔼 i, g i y) := by
    funext y
    rw [markedError,traceWeight,Finset.mul_expect,Finset.expect_mul]
    refine Finset.expect_congr rfl fun i _ => ?_
    unfold g topRowError principalRow
    ring
  rw [he]
  refine ⟨integrable_rows g hi,?_⟩
  rw [integral_rows g hi]
  exact Finset.expect_congr rfl fun i _ => integral_const_mul _ _

end SarnakK.OrdinaryLaw
