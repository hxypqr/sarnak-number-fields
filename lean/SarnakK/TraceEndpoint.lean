module

public import SarnakK.BallEndpoint
public import SarnakK.TraceEstimates

/-!
# Two separate tasks for ordinary recovery

One-site reconstruction is independent of the inverse theorem
and local uniformity. The maximal test bound has no dependence
on the choice of observation, the number of shifts or the code.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def TraceRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, (∀ p, FieldExterior (L.law p : Measure (TimedOrbit K))) →
    ∀ M : ℝ, 1 ≤ M → Nonempty (TraceFit L M)

def WeightedSigns (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, Nonempty (SignEnvelope L W)

theorem observations_of_traces (hf : TraceRecovery K) (hw : WeightedSigns K W) :
    ObservationInput K W := by
  intro e hl Ω hΩ hb R hR U hu s hne _
  obtain ⟨F,hF,hf'⟩ := hf e Ω hΩ hb R hR U hu
  obtain ⟨G,hG,hw'⟩ := hw e hl Ω hΩ hb R hR U hu
  refine ⟨F ∩ G,inter_mem hF hG,?_⟩
  intro A hA L he
  obtain ⟨j,hj⟩ := hne
  obtain ⟨M,hM,hcov⟩ := observation_box e A s j
  obtain ⟨Z⟩ := hf' A (hA.trans Set.inter_subset_left) L he M hM
  obtain ⟨P⟩ := hw' A (hA.trans Set.inter_subset_right) L
  have ht := hR.mono_left hu
  exact ⟨(Z.estimates P ht (zero_le_one.trans hM) he).observation s j ht hj hcov⟩

theorem both_of_trace_estimates
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (hf : Hypothesis K → TraceRecovery K)
    (hw : Hypothesis K → WeightedSigns K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_ball_estimates hi hm hv hl (fun h => observations_of_traces (hf h) (hw h))

end SarnakK.Hecke
