module

public import SarnakK.RowBridgeEndpoint

/-!
# Local dictionaries in the conditional arithmetic theorem
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def BlockRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, (∀ p, FieldExterior (L.law p : Measure (TimedOrbit K))) →
    Nonempty (BlockFit L)

theorem observations_of_blocks (hf : BlockRecovery K) (hw : WeightedSigns K W) :
    ObservationInput K W := by
  intro e hl Ω hΩ hb R hR U hu s hne _
  obtain ⟨F,hF,hf'⟩ := hf e Ω hΩ hb R hR U hu
  obtain ⟨G,hG,hw'⟩ := hw e hl Ω hΩ hb R hR U hu
  refine ⟨F ∩ G,inter_mem hF hG,?_⟩
  intro A hA L he
  obtain ⟨j,hj⟩ := hne
  obtain ⟨M,hM,hcov⟩ := observation_box e A s j
  obtain ⟨Z⟩ := hf' A (hA.trans Set.inter_subset_left) L he
  obtain ⟨P⟩ := hw' A (hA.trans Set.inter_subset_right) L
  have ht := hR.mono_left hu
  exact ⟨(Z.estimates P M ht (zero_le_one.trans hM) he).observation s j ht hj hcov⟩

theorem both_of_block_estimates
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (hf : Hypothesis K → BlockRecovery K)
    (hw : Hypothesis K → WeightedSigns K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_ball_estimates hi hm hv hl (fun h => observations_of_blocks (hf h) (hw h))

end SarnakK.Hecke
