module

public import SarnakK.TimedMoment
public import SarnakK.LoweredDecay

/-!
# From the time-resolved law to ordinary recovery

The two inputs on the probabilistic side are separated here. One
concerns a single prediction, and the other concerns its joint product
under the sampled prime rows. The product comparison need only hold
for the one finite list of shifts in the requested moment.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory PrimeClasses OrdinaryLaw PrimeTransfer
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

def OriginRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∀ ν : FiniteMeasure (TimedOrbit K),
      TimedSamples e Ω R (U : Filter ℕ) (ν : Measure (TimedOrbit K)) →
      TimedApprox (ν : Measure (TimedOrbit K))

def PredictedRows (K : Type) [Field K] [NumberField K] (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
    ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∀ ν : FiniteMeasure (TimedOrbit K),
      TimedSamples e Ω R (U : Filter ℕ) (ν : Measure (TimedOrbit K)) →
      TimedApprox (ν : Measure (TimedOrbit K)) →
    ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card → ∀ ε : ℝ, 0 < ε →
      ∃ j ∈ s, ∃ B : RowFrame e s.card,
      LogPrimeAsymptotic B.T B.P ∧ KaiVolumeInput K
        (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card ∧
      ∃ D : MixedRows (s := s) B W j, ∃ c : ℂ, ∀ n,
        ‖(predictedMoment (ν : Measure (TimedOrbit K)) s : ℂ) - c * D.moment n‖ ≤ ε

theorem mixtures_of_predicted_rows {W : ℕ → Set (ℤ → ℂ)}
    (ho : OriginRecovery K) (hp : PredictedRows K W) : MixedRealization K W := by
  intro e hl Ω hΩ hb s hs he R hR ε hε
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu := hR.mono_left hU
  obtain ⟨ν,hν,_⟩ := timed_limit e Ω hΩ R U hu
  have ha := ho e Ω hΩ hb R hR U hU ν hν
  obtain ⟨φ,hφ,hclose⟩ := extract_uniform hU (hν.moment hΩ hb hu ha s) (half_pos hε)
  obtain ⟨j,hj,B,hsum,hvol,D,c,hc⟩ := hp e hl Ω hΩ hb R hR U hU ν hν ha s hs he
    (ε/2) (half_pos hε)
  refine ⟨φ,hφ,j,hj,B,hsum,hvol,D,c,fun n => ?_⟩
  let m := predictedMoment (ν : Measure (TimedOrbit K)) s
  have he' : ‖(evenAverage e Ω s (R (φ n)) : ℂ) - m‖ ≤ ε / 2 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hclose n
  have ht := norm_add_le ((evenAverage e Ω s (R (φ n)) : ℂ) - m) ((m : ℂ) - c * D.moment n)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans ((add_le_add he' (hc n)).trans_eq (add_halves ε))

theorem both_of_lowered_and_predicted {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hecke.Hypothesis K → ∃ T : ℕ → Finset (𝓞 K), DyadicGain T ∧
      ∀ e : Coordinates K, LoweredDecay T e (pulledTests e W))
    (ho : OriginRecovery K) (hp : PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_sparse_and_mixtures hi ?_ (mixtures_of_predicted_rows ho hp)
  intro hK e
  obtain ⟨T,hg,hu⟩ := hs hK
  exact sparse_of_separated (sparse_of_lowered hg (hu e))

end SarnakK
