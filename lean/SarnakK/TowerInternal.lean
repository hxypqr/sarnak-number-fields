module

public import SarnakK.TowerComparisonConclusion
public import SarnakK.AnalyticKSource
public import SarnakK.DetectKMalcev
public import SarnakK.KaiKBoxReduction
public import SarnakK.PlaneKWCube
public import SarnakK.RowsKFixed

/-!
# Closing the local comparison and lifting argument

The graph and window assertions are proved here. The inverse theorem,
the prime correlation estimate, central factorization and the analytic
functional equations remain explicit premises.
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

open MarkGraph

theorem comparison_windows (e : Coordinates K) (hd : ∀ s, CentralEstimate e (s*s)) :
    ComparisonWindows e := by
  intro A _ a ha
  have hb : 1 < (100000000 : ℕ) := by decide
  refine ⟨100000000,le_rfl,?_⟩
  exact (nonabelian_of_rows A e ha hb hd (fixed_rows e)).comparisons ha hb (cube_weyl e)

theorem both_of_sources (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  have hg (e : Coordinates K) := comparison_windows e
    (fun s => (hd e (s*s)).adapted.intrinsic.metric.integral.central)
  exact both_of_comparisons hi hv (fun e s => (hd e s).adapted.intrinsic)
    hn.equation hz (fun _ => hg)

theorem chowla_sarnak_of_sources (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K)
    (hzero : ZeroFreeGerms K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  have hk := (hypothesis_iff_zeroFree (hn.with_zeta hz) hz.trivial).mpr hzero
  obtain ⟨h₁,h₂⟩ := both_of_sources hi hv hd hn hz
  exact ⟨h₁ hk,h₂ hk⟩

end SarnakK.Hecke
