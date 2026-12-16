module

public import SarnakK.PrefixBridgeSchedule
public import SarnakK.SourceRecovery

/-!
# The conditional endpoint before prefix removal

Only the individual dictionaries, their finite residue variance,
and the error on their separate windows enter the recovery input.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def PrefixRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, (∀ p, FieldExterior (L.law p : Measure (TimedOrbit K))) →
    ∀ μ : FiniteMeasure (TimedOrbit K),
    TimedSamples e (closedBall 0 (3*L.B)) R (U : Filter ℕ) μ →
    FieldExterior (μ : Measure (TimedOrbit K)) → Nonempty (PrefixScheme L)

theorem PrefixRecovery.source (h : PrefixRecovery K) : SourceRecovery K := by
  intro e Ω hΩ hb R hR U hu
  obtain ⟨G,hG,hg⟩ := h e Ω hΩ hb R hR U hu
  refine ⟨G,hG,?_⟩
  intro A hA L he μ hμ hx
  obtain ⟨S⟩ := hg A hA L he μ hμ hx
  let _ := S.finite
  exact ⟨S.codes,S.observation,S.pick,fun n => (S.D n).observe_measurable,
    fun n => (S.D n).observe_bound,S.read_words,S.source_mean (hR.mono_left hu) hμ⟩

theorem both_of_waves_and_prefix
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      A.WaveCells e (pulledTests e W))
    (hf : Hypothesis K → PrefixRecovery K)
    (hw : Hypothesis K → WeightedSigns K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_waves_and_source hi hm hv hl (fun h => (hf h).source) hw

end SarnakK.Hecke
