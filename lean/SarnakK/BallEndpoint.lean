module

public import SarnakK.BallObservation
public import SarnakK.LevelRecovery

/-!
# Recovery and amplification on complete prime balls

The two internal tasks are construction of the dictionaries with
their individual estimates and construction of the amplified levels.
The latter need only be supplied on one complete ball per coordinate
system. Both constructions may use the Hecke hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def ObservationInput (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
      ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
      ∀ L : UpperBox e Ω R U A,
        (∀ n, FieldExterior (L.law n : Measure (TimedOrbit K))) →
        Nonempty (BallObservation L W s)

theorem even_of_observations
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (ho : ObservationInput K W) : EvenRecovery K := by
  intro e hl Ω hΩ hb s hne he
  change Tendsto (evenAverage e Ω s) atTop (𝓝 0)
  have hs : 2 ≤ s.card := by
    have hp := Finset.card_pos.mpr hne
    obtain ⟨m,hm'⟩ := he
    omega
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  have hx (n : ℕ) : ∃ r : ℝ, (n : ℝ) ≤ r ∧ ε ≤ dist (evenAverage e Ω s r) 0 := by
    by_contra! hsmall
    exact hbad ((eventually_ge_atTop (n : ℝ)).mono fun r hr => hsmall r hr)
  choose R hR hfail using hx
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hr := ht.mono_left hu
  obtain ⟨μ,hμ,_⟩ := timed_limit e Ω hΩ R U hr
  have ha := hm.origin e Ω hΩ hb R ht U hu μ hμ
  obtain ⟨G,hG,hobs⟩ := ho e hl Ω hΩ hb R ht U hu s hne he
  obtain ⟨A,hA,⟨L⟩⟩ := upper_box hm e Ω hΩ R U hr hG
  obtain ⟨Z⟩ := hobs A hA L (fun n => (L.samples n).field_exterior Metric.isBounded_closedBall
    ((convex_closedBall _ _).addHaar_frontier volume) ht hu hm.windows)
  have hn := hμ.moment hΩ hb hr ha s
  rw [Z.cancel hμ hΩ hb hr hi (hv e _ hs) hs he] at hn
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hn ε hε).exists
  exact (hfail n).not_gt hn'

theorem both_of_ball_estimates
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, ∃ A : BallSupply K,
      DyadicLevels A.T e (pulledTests e W))
    (ho : Hypothesis K → ObservationInput K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    refine both_of_even_recovery ?_ (even_of_observations hi hm hv (ho hK))
    intro _ e
    obtain ⟨A,ha⟩ := hl hK e
    exact shortBoxInput_of_interval e hi (maximalTestDecay_of_sparse
      (sparse_of_separated (sparse_of_levels A.T e A.lower A.inj A.bounds ha)))
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
