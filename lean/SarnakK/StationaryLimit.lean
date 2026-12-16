module

public import SarnakK.OrdinaryStationarity

/-!
# Stationarity of an ordinary limit measure

The normalized counting measures need only converge along a nontrivial
filter. For each bounded continuous observable, the translated average
has the same limit by the constant time weight case of `time_shift`.
Finite Borel measure uniqueness then gives invariance under each shift.
-/

@[expose] public section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction NumberField BigOperators Classical

theorem stationary_limit {K : Type} [Field K] [NumberField K]
    {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (f : 𝓞 K → X) (μ : Measure X) [IsFiniteMeasure μ]
    (R : ℕ → ℝ) {l : Filter ℕ} [l.NeBot] (hR : Tendsto R l atTop)
    (hlim : ∀ g : X →ᵇ ℝ, Tendsto (fun j =>
      (∑ n ∈ region e Ω (R j), g (f n)) / (R j) ^ Module.finrank ℚ K) l
      (𝓝 (∫ x, g x ∂μ)))
    (S : 𝓞 K → X → X) (hc : ∀ i, Continuous (S i))
    (hf : ∀ n i, f (n+i) = S i (f n)) (i : 𝓞 K) :
    MeasurePreserving (S i) μ μ := by
  refine ⟨(hc i).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (hc i).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have hbound (n : 𝓞 K) : |g (f n)| ≤ ‖g‖ + 1 := by
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have hshift := (time_shift e Ω hΩ hb (a := fun _ => 1) (A := 1)
    zero_lt_one (fun _ => by simp) uniformContinuous_const i
    (fun n => g (f n)) (by positivity : 0 < ‖g‖ + 1) hbound).comp hR
  have hzero : Tendsto (fun j =>
      (∑ n ∈ region e Ω (R j), g (S i (f n))) / (R j) ^ Module.finrank ℚ K -
      (∑ n ∈ region e Ω (R j), g (f n)) / (R j) ^ Module.finrank ℚ K) l (𝓝 0) := by
    simpa only [Function.comp_def, timeAverage, one_mul, hf] using hshift
  have htranslated : Tendsto (fun j =>
      (∑ n ∈ region e Ω (R j), g (S i (f n))) / (R j) ^ Module.finrank ℚ K) l
      (𝓝 (∫ x, g (S i x) ∂μ)) :=
    hlim (g.compContinuous ⟨S i, hc i⟩)
  exact sub_eq_zero.mp (tendsto_nhds_unique (htranslated.sub (hlim g)) hzero)

end SarnakK.OrdinaryLaw
