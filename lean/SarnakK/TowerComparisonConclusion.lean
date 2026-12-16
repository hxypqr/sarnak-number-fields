module

public import SarnakK.TowerLocalPhase
public import SarnakK.PhaseKComparisons
public import SarnakK.DetectKIntrinsic
public import SarnakK.AnalyticKClassical
public import SarnakK.KaiKEndpoint

/-!
# Reduction of both conclusions to polynomial comparisons

The analytic assumptions here are the fixed non-norm equation and
the classical completed Dedekind zeta identity. The local comparison
can use the intrinsic central estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open Malcev MarkWave WeightedDescent.Harmonic

open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

def ComparisonWindows (e : Coordinates K) : Prop :=
  ∀ A : BallSupply K, ThinBall A →
    ∀ a : ℕ, 0 < a → ∃ b : ℕ, 100000000 ≤ b ∧ ComparisonReduction A e a b

theorem ComparisonWindows.nested (hK : Hypothesis K) (hn : NormAlternative K)
    (hl : ConductorEstimate K) {e : Coordinates K} (h : ComparisonWindows e) :
    NestedWindows e := by
  intro U A hin hA a ha
  obtain ⟨b,hb,hr⟩ := h A hA a ha
  have hb' : 32 ≤ b := by omega
  have hv := ((hr.prepared ha (by omega)).selected ha hb).vertical hK hn hl hin hA ha hb'
  exact ⟨b,hb',(hv.noHorizontal hA ha (by omega)).regular ha⟩

theorem both_of_comparisons (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hn : NonNormEquation K) (hz : DedekindEquation K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  have hc := hn.with_zeta hz
  exact both_of_nested_inputs hi.coordinate hv (fun e s => (hd e (s^2)).metric.integral) hc
    fun hK e => (hg hK e).nested hK hn.alternative (hc.conductor hK)

theorem uniform_of_comparisons (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hn : NonNormEquation K) (hz : DedekindEquation K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e)
    (hzero : ZeroFreeGerms K) : ∀ e : Coordinates K, UniformSarnak e :=
  (both_of_comparisons hi hv hd hn hz hg).2
    ((hypothesis_iff_zeroFree (hn.with_zeta hz) hz.trivial).mpr hzero)

end SarnakK.Hecke
