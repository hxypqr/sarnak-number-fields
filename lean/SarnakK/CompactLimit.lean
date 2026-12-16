module

public import SarnakK.CompactOrbit
public import SarnakK.EmpiricalLimit
public import SarnakK.StationaryLimit
public import SarnakK.RecordRecovery

/-!
# The ordinary sign process on a bounded Jordan window

All fractional signs and all integral residue coordinates are sampled
at once. The weak limit is invariant under integral translations. For
every finite product its moment is the limit of the original lattice
averages with normalization by the dilation volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Y" => CompactOrbit K

def Samples (e : Coordinates K) (Ω : Set (Fin dK → ℝ)) (R : ℕ → ℝ) (l : Filter ℕ)
    (μ : Measure Y) : Prop :=
  ∀ g : Y →ᵇ ℝ, Tendsto (fun j =>
    (∑ n ∈ region e Ω (R j), g (state e n)) / (R j) ^ dK) l (𝓝 (∫ x, g x ∂μ))

def signProduct (s : Finset (𝓞 K)) (x : Y) : ℝ :=
  ∏ i ∈ s, readSign (i : K) x

theorem continuous_signProduct (s : Finset (𝓞 K)) : Continuous (signProduct s) :=
  continuous_finsetProd (f := fun (i : 𝓞 K) (x : Y) => readSign (i : K) x) s
    (fun i _ => continuous_readSign _)

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} {μ : Measure (CompactOrbit K)}

theorem Samples.moment (h : Samples e Ω R l μ) (s : Finset (𝓞 K)) :
    Tendsto (fun j => evenAverage e Ω s (R j)) l (𝓝 (∫ x, signProduct s x ∂μ)) := by
  let g : C(Y,ℝ) := ⟨signProduct s,continuous_signProduct s⟩
  have ht := h (BoundedContinuousFunction.mkOfCompact g)
  change Tendsto (fun j => (∑ n ∈ region e Ω (R j), signProduct s (state e n)) /
    (R j) ^ dK) l (𝓝 (∫ x, signProduct s x ∂μ)) at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [evenAverage,signProduct,readSign_state_integral]

theorem Samples.stationary [l.NeBot] [IsFiniteMeasure μ] (h : Samples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (i : 𝓞 K) : MeasurePreserving (shiftState e i) μ μ := by
  letI := compactOrbit_secondCountable K
  letI := compactOrbit_borel K
  exact stationary_limit e Ω hΩ hb (state e) μ R hR h
    (shiftState e) (continuous_shiftState e) (state_add e) i

set_option maxHeartbeats 1200000 in
theorem compact_limit (e : Coordinates K) (Ω : Set (Fin dK → ℝ))
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (R : ℕ → ℝ) (U : Ultrafilter ℕ) (hR : Tendsto R (U : Filter ℕ) atTop) :
    ∃ ν : FiniteMeasure Y, Samples e Ω R (U : Filter ℕ) (ν : Measure Y) ∧
      (∀ i, MeasurePreserving (shiftState e i) (ν : Measure Y) (ν : Measure Y)) ∧
      ∀ s : Finset (𝓞 K), Tendsto (fun j => evenAverage e Ω s (R j)) (U : Filter ℕ)
        (𝓝 (∫ x, signProduct s x ∂(ν : Measure Y))) := by
  letI := compactOrbit_borel K
  obtain ⟨ν,hν⟩ := empirical_limit e Ω hΩ (state e) R U hR
  have h : Samples e Ω R (U : Filter ℕ) (ν : Measure Y) := hν
  exact ⟨ν,h,Samples.stationary h hΩ hb hR,Samples.moment h⟩

end SarnakK.OrdinaryLaw
