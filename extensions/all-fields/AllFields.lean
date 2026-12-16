module
public import SarnakK.AnalyticKPackage
public import FLTReuse.Mb863247be1ef9c3e
public import SarnakK.TowerComparisonConclusion

/-! # All-signature Dedekind input and its consequences for both Sarnak statements -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField PrimeTransfer PrimeClasses OrdinaryLaw
open Malcev MarkWave WeightedDescent.Harmonic
open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod

theorem dedekindEquation (K : Type) [Field K] [NumberField K] : DedekindEquation K := by
  obtain ⟨Λ,_,hr,hs,⟨ξ,hd,hξ,hg⟩,_,_⟩ := NumberField.exists_completedDedekindZeta_package K
  exact DedekindEquation.of_log_order Λ ξ hr hs hd hξ hg

theorem NonNormEquation.all_completed {K : Type} [Field K] [NumberField K] (h : NonNormEquation K) :
    CompletedHecke K := h.with_zeta (dedekindEquation K)

variable {K : Type} [Field K] [NumberField K]

theorem both_of_comparisons_nonNorm (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hn : NonNormEquation K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_comparisons hi hv hd hn (dedekindEquation K) hg

theorem uniform_of_comparisons_nonNorm (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hn : NonNormEquation K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e)
    (hzero : ZeroFreeGerms K) : ∀ e : Coordinates K, UniformSarnak e :=
  uniform_of_comparisons hi hv hd hn (dedekindEquation K) hg hzero

end SarnakK.Hecke
