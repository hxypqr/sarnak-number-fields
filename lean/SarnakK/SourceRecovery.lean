module

public import SarnakK.SourceEstimate
public import SarnakK.HeckeBridgeWaves

/-!
# The source-window form of the two recovery estimates

The source is a single fixed box of radius 3B. Only the target
observation and its finite word representation vary with the scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def SourceRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, (∀ p, FieldExterior (L.law p : Measure (TimedOrbit K))) →
    ∀ μ : FiniteMeasure (TimedOrbit K),
    TimedSamples e (closedBall 0 (3*L.B)) R (U : Filter ℕ) μ →
    FieldExterior (μ : Measure (TimedOrbit K)) →
    ∃ D : BallCodes A, ∃ F : ℕ → TimedOrbit K → ℝ, ∃ pick : ∀ n, TimedOrbit K → D.J n,
      (∀ n, Measurable (F n)) ∧ (∀ n y, |F n y| ≤ 1) ∧
      (∀ n, ∀ᵐ y ∂(L.law (D.P n) : Measure (TimedOrbit K)), ∀ i ∈ cube e (D.P n),
        D.f n (pick n y) i = F n (timedShift e i y)) ∧
      Tendsto (fun n => sourceMean e (A.T (D.P n)) μ (F n)) atTop (𝓝 0)

theorem SourceRecovery.sliding (h : SourceRecovery K) (hm : MitsuiBalls K) :
    SlidingRecovery K := by
  intro e Ω hΩ hb R hR U hu
  obtain ⟨G,hG,hg⟩ := h e Ω hΩ hb R hR U hu
  obtain ⟨B,hB,hb'⟩ := common_source_ball e
  refine ⟨G ∩ B,inter_mem hG hB,?_⟩
  intro A hA L he
  have hr := hR.mono_left hu
  obtain ⟨μ,hμ,_⟩ := timed_limit e (closedBall (0 : V) (3*L.B)) isBounded_closedBall R U hr
  have hx := hμ.field_exterior isBounded_closedBall
    ((convex_closedBall _ _).addHaar_frontier volume) hR hu hm.windows
  obtain ⟨D,F,pick,hf,hF,hw,hs⟩ := hg A (hA.trans Set.inter_subset_left) L he μ hμ hx
  exact sliding_of_source L D hr isBounded_closedBall hμ
    (hb' A (hA.trans Set.inter_subset_right) L.B) F hf hF pick hw hs

theorem both_of_waves_and_source
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → SourceRecovery K)
    (hw : Hypothesis K → WeightedSigns K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    have ho := observations_of_traces ((hf hK).sliding hm).traces (hw hK)
    refine both_of_even_recovery ?_ (even_of_observations hi hm hv ho)
    intro _ e
    obtain ⟨A,ha⟩ := hl hK e
    exact shortBoxInput_of_interval e hi (maximalTestDecay_of_sparse
      (sparse_of_separated (A.sparse_of_cells e (A.levels_of_waves e ha))))
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
