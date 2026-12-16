module

public import SarnakK.TowerPacketConclusion
public import SarnakK.RealizeKFiltered
public import SarnakK.DetectKComparison
public import SarnakK.AnalyticKTheta
public import SarnakK.PhaseKCriterion

/-!
# The remaining local phase problem and four external inputs

The proof runs the finite lifting estimates on the same graph as the
Fourier packet test, with substantial correlation at every retained
vertex. The Archimedean witness is constructed after the lifts.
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

def LocalPhaseWindows (e : Coordinates K) : Prop :=
  ∀ A : BallSupply K, ThinBall A →
    ∀ a : ℕ, 0 < a → ∃ b : ℕ, 100000000 ≤ b ∧ LocalPhaseReduction A e a b

theorem LocalPhaseWindows.nested (hK : Hypothesis K) (hn : NormAlternative K)
    (hl : ConductorEstimate K) {e : Coordinates K} (h : LocalPhaseWindows e) :
    NestedWindows e := by
  intro U A hin hA a ha
  obtain ⟨b,hb,hr⟩ := h A hA a ha
  have hb' : 32 ≤ b := by omega
  have hv := (hr.selected ha hb).vertical hK hn hl hin hA ha hb'
  exact ⟨b,hb',(hv.noHorizontal hA ha (by omega)).regular ha⟩

/-- The local phase argument may use the central estimate. The input for
prime elements refers only to the fixed basis of the ring of integers. -/
theorem both_of_local_phase (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), MetricCentralEstimate e s)
    (hn : HeckeTheta K)
    (hg : Hypothesis K → ∀ e : Coordinates K, LocalPhaseWindows e) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_nested_inputs hi.coordinate hv (fun e s => (hd e (s^2)).integral) hn.completed
    fun hK e => (hg hK e).nested hK (hn.completed.equation hK).alternative
      (hn.completed.conductor hK)

end SarnakK.Hecke
