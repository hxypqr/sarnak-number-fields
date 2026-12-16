module

public import SarnakK.EmpiricalWindow

/-!
# Weak limits on a family of ordinary windows

A single ultrafilter can be used for every bounded region and every
compact state space. The total masses are only bounded above. This
includes windows of volume zero and avoids dividing by the point count.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction NumberField Classical ENNReal NNReal

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [BorelSpace X]

theorem empirical_limit (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (f : 𝓞 K → X) (R : ℕ → ℝ)
    (U : Ultrafilter ℕ) (hR : Tendsto R (U : Filter ℕ) atTop) :
    ∃ μ : FiniteMeasure X, ∀ g : X →ᵇ ℝ,
      Tendsto (fun j => (∑ n ∈ region e Ω (R j), g (f n)) / (R j) ^ Module.finrank ℚ K)
        (U : Filter ℕ) (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  obtain ⟨C,hC,hcard⟩ := region_card_bound e Ω hΩ
  let V (j : ℕ) : FiniteMeasure X := ⟨empirical e Ω f (R j),inferInstance⟩
  let c : ℝ≥0 := ⟨C,hC.le⟩
  have hc : ∀ᶠ j in (U : Filter ℕ), (V j).mass ≤ c := by
    filter_upwards [hR.eventually (eventually_gt_atTop 0),hR.eventually hcard] with j hj h
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, ← ENNReal.ofReal_coe_nnreal]
    exact empirical_mass_le e Ω f hj h
  have hweak : ∃ μ ∈ {ν : FiniteMeasure X | ν.mass ≤ c},
      Tendsto V (U : Filter ℕ) (𝓝 μ) := by
    simp only [Tendsto, ← Ultrafilter.coe_map]
    apply (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X c).ultrafilter_le_nhds'
    exact Ultrafilter.mem_map.mpr hc
  obtain ⟨μ,_,hμ⟩ := hweak
  refine ⟨μ,fun g => ?_⟩
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  exact integral_empirical e Ω f (R j) g.toContinuousMap

/-- A single test can be recovered along ordinary indices. The
approximation is uniform from the first chosen index onwards. -/
theorem extract_uniform {u : ℕ → ℝ} {a : ℝ} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (hu : Tendsto u l (𝓝 a)) {ε : ℝ} (he : 0 < ε) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ j, |u (φ j) - a| ≤ ε := by
  have h (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ |u n - a| ≤ ε := by
    have hn : ∀ᶠ n in l, j ≤ n := (eventually_ge_atTop j).filter_mono hl
    obtain ⟨n,hn',ha⟩ := (hn.and (Metric.tendsto_nhds.mp hu ε he)).exists
    exact ⟨n,hn',by rw [Real.dist_eq] at ha; exact ha.le⟩
  choose φ hφ hv using h
  exact ⟨φ,tendsto_atTop_mono hφ tendsto_id,hv⟩

end SarnakK.OrdinaryLaw
