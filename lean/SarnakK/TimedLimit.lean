module

public import SarnakK.CompactLimit

/-!
# Joint limits of time, signs and residues

The Euclidean time coordinate is kept in the ambient space. Its samples
belong to the given bounded region, so the joint empirical measures
have common compact support. The region need not have positive volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction NumberField Classical ENNReal NNReal

abbrev TimedOrbit (K : Type) [Field K] [NumberField K] :=
  (Fin (Module.finrank ℚ K) → ℝ) × CompactOrbit K

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def timedState (e : Coordinates K) (R : ℝ) (n : 𝓞 K) : Y :=
  (pt e R n, state e n)

def TimedSamples (e : Coordinates K) (Ω : Set V) (R : ℕ → ℝ) (l : Filter ℕ)
    (μ : Measure Y) : Prop :=
  ∀ g : Y →ᵇ ℝ, Tendsto (fun j =>
    (∑ n ∈ region e Ω (R j), g (timedState e (R j) n)) / (R j) ^ dK)
    l (𝓝 (∫ x, g x ∂μ))

theorem timed_borel (K : Type) [Field K] [NumberField K] : BorelSpace (TimedOrbit K) := by
  letI := compactOrbit_borel K
  letI := compactOrbit_secondCountable K
  infer_instance

theorem timed_limit (e : Coordinates K) (Ω : Set V) (hΩ : Bornology.IsBounded Ω)
    (R : ℕ → ℝ) (U : Ultrafilter ℕ) (hR : Tendsto R (U : Filter ℕ) atTop) :
    ∃ ν : FiniteMeasure Y, TimedSamples e Ω R (U : Filter ℕ) (ν : Measure Y) ∧
      ∀ᵐ y ∂(ν : Measure Y), y.1 ∈ closure Ω := by
  letI := timed_borel K
  obtain ⟨C,hC,hcard⟩ := region_card_bound e Ω hΩ
  let M (j : ℕ) : FiniteMeasure Y := ⟨empirical e Ω (timedState e (R j)) (R j), inferInstance⟩
  let c : ℝ≥0 := ⟨C,hC.le⟩
  let S : Set Y := (closure Ω) ×ˢ Set.univ
  have hS : IsCompact S := hΩ.isCompact_closure.prod isCompact_univ
  have hc : ∀ᶠ j in (U : Filter ℕ), (M j).mass ≤ c ∧ M j Sᶜ = 0 := by
    filter_upwards [hR.eventually (eventually_gt_atTop 0),hR.eventually hcard] with j hj h
    constructor
    · apply ENNReal.coe_le_coe.mp
      rw [FiniteMeasure.ennreal_mass, ← ENNReal.ofReal_coe_nnreal]
      exact empirical_mass_le e Ω (timedState e (R j)) hj h
    · apply (FiniteMeasure.null_iff_toMeasure_null (M j) _).mpr
      change empirical e Ω (timedState e (R j)) (R j) Sᶜ = 0
      rw [empirical,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
      suffices hzero : (∑ n ∈ region e Ω (R j),
          Measure.dirac (timedState e (R j) n) Sᶜ) = 0 by rw [hzero,mul_zero]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hmem : timedState e (R j) n ∈ S :=
        ⟨subset_closure ((mem_region e Ω hΩ hj n).mp hn),Set.mem_univ _⟩
      rw [Measure.dirac_apply' _ hS.isClosed.measurableSet.compl]
      exact Set.indicator_of_notMem (show timedState e (R j) n ∉ Sᶜ from fun h => h hmem) _
  have hweak : ∃ ν ∈ {ν : FiniteMeasure Y | ν.mass ≤ c ∧ ν Sᶜ = 0},
      Tendsto M (U : Filter ℕ) (𝓝 ν) := by
    simp only [Tendsto, ← Ultrafilter.coe_map]
    apply (isCompact_setOfPred_finiteMeasure_le_of_isCompact c hS).ultrafilter_le_nhds'
    exact Ultrafilter.mem_map.mpr hc
  obtain ⟨ν,⟨_,hs⟩,hν⟩ := hweak
  refine ⟨ν,fun g => ?_,?_⟩
  · have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    exact integral_empirical e Ω (timedState e (R j)) (R j) g.toContinuousMap
  · have hv : ∀ᵐ y ∂(ν : Measure Y), y ∈ S :=
      ae_iff.mpr ((FiniteMeasure.null_iff_toMeasure_null ν Sᶜ).mp hs)
    exact hv.mono fun _ hy => hy.1

theorem TimedSamples.forget {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} {μ : Measure Y} (h : TimedSamples e Ω R l μ) :
    Samples e Ω R l (μ.map Prod.snd) := by
  letI := compactOrbit_borel K
  intro g
  rw [integral_map measurable_snd.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact h (g.compContinuous ⟨Prod.snd,continuous_snd⟩)

end SarnakK.OrdinaryLaw
