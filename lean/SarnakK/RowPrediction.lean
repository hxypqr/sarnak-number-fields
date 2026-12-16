module

public import SarnakK.LiftPredictions

/-!
# The exact row identity

One multiplier is shared by all sites. A shift of the source first
centres at j. Stationarity on the target then inserts a free integral
shift i. The sign of each clipped prediction is reversed to match
the dictionary fit. Both sign factors cancel at even order.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def clipped (ν : Measure Y) (a : 𝓞 K) (y : Y) : ℝ :=
  max (-1) (min 1 (prediction ν (a : K) y))

theorem clipped_bound (ν : Measure Y) (a : 𝓞 K) (y : Y) : |clipped ν a y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clipped_measurable (ν : Measure Y) (a : 𝓞 K) : Measurable (clipped ν a) :=
  measurable_const.max (measurable_const.min (prediction_measurable ν _))

theorem clipped_ae (ν : Measure Y) [IsFiniteMeasure ν] (a : 𝓞 K) :
    clipped ν a =ᵐ[ν] prediction ν (a : K) := by
  filter_upwards [prediction_bound ν (a : K)] with y hy
  exact (show max (-1) (min 1 (prediction ν (a : K) y)) = _ by
    rw [min_eq_right (abs_le.mp hy).2,max_eq_right (abs_le.mp hy).1])

def rowPrediction (e : Coordinates K) (Ω : Set V) (ν : Measure Y)
    (s : Finset (𝓞 K)) (j p i : 𝓞 K) (y : Y) : ℝ :=
  markBase e p (timedData K (timedShift e i y)) * (timeMask e Ω p y.1 *
    ∏ t ∈ s, -clipped ν (i + (t-j)*p) y)

theorem rowPrediction_integrable (e : Coordinates K) (Ω : Set V) (ν : Measure Y)
    [IsFiniteMeasure ν] (s : Finset (𝓞 K)) (j p i : 𝓞 K) :
    Integrable (rowPrediction e Ω ν s j p i) ν := by
  let := timed_borel K
  have hm : Measurable (rowPrediction e Ω ν s j p i) :=
    ((measurable_markBase e p).comp ((measurable_timedData K).comp
      (continuous_timedShift e i).measurable)).mul
      (((timeMask_measurable e Ω p).comp measurable_fst).mul
        (Finset.measurable_prod (f := fun t : 𝓞 K => fun y => -clipped ν (i+(t-j)*p) y)
          s (fun t _ => (clipped_measurable ν _).neg)))
  refine (integrable_const (μ := ν) (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,rowPrediction,abs_mul,abs_mul,Finset.abs_prod]
  have hc : (∏ t ∈ s, |-clipped ν (i+(t-j)*p) y|) ≤ 1 := by
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun t _ => by rw [abs_neg]; exact clipped_bound _ _ _)
  rw [abs_of_nonneg (markBase_nonneg _ _ _)]
  refine (mul_le_of_le_one_left (by positivity) (markBase_le_one _ _ _)).trans ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans (timeMask_bound _ _ _ _)

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option maxHeartbeats 800000 in
theorem TimedSamples.row_identity (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hb' : volume (frontier Ψ) = 0) {p : 𝓞 K} (hp : p ≠ 0)
    (hs : Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (s : Finset (𝓞 K)) (he : Even s.card) (j i : 𝓞 K) :
    (∫ y, rowPrediction e Ω ν s j p i y ∂ν) = predictedMoment μ s := by
  let u (t : 𝓞 K) := (t : K) - j
  let g (x : Y) := markBase e p (timedData K x) * (timeMask e Ω p x.1 *
    ∏ t ∈ s, prediction ν ((p : K) * u t) x)
  have hg : Measurable g := ((measurable_markBase e p).comp (measurable_timedData K)).mul
    (((timeMask_measurable e Ω p).comp measurable_fst).mul
      (Finset.measurable_prod (f := fun t => prediction ν ((p : K) * u t))
        s (fun t _ => prediction_measurable ν _)))
  have ht := hν.stationary hΨ hb' hR i
  have hmap := integral_map (μ := ν) ht.measurable.aemeasurable hg.aestronglyMeasurable
  rw [ht.map_eq] at hmap
  have heq : (∫ y, g y ∂ν) = predictedMoment μ s :=
    (h.lift_product hb hR hν hΨ hp hs s he u).trans (h.recentre hΩ hb hR s j)
  refine Eq.trans ?_ (hmap.symm.trans heq)
  have ha (t : ↥s) : ∀ᵐ y ∂ν,
      clipped ν (i+(t.val-j)*p) y = prediction ν ((p : K)*u t.val) (timedShift e i y) := by
    filter_upwards [clipped_ae ν (i+(t.val-j)*p),
      hν.prediction_shift hΨ hb' hR i ((p : K)*u t.val)] with y hy hy'
    refine hy.trans (Eq.trans ?_ hy'.symm)
    have hc : ((i+(t.val-j)*p : 𝓞 K) : K) = (p : K)*u t.val + i := by
      unfold u
      push_cast
      ring
    rw [hc]
  refine integral_congr_ae ((ae_all_iff.mpr ha).mono fun y hy => ?_)
  unfold rowPrediction g
  have hsign (a : 𝓞 K) : -clipped ν a y = (-1:ℝ) * clipped ν a y := by ring
  simp only [hsign,Finset.prod_mul_distrib,Finset.prod_const,he.neg_one_pow,one_mul]
  exact congrArg (fun a : ℝ => markBase e p (timedData K (timedShift e i y)) *
    (timeMask e Ω p y.1 * a)) (Finset.prod_congr rfl fun t ht' => hy ⟨t,ht'⟩)

end SarnakK.OrdinaryLaw
