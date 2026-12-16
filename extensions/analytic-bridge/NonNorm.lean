module

public import AllFields
public import SarnakK.TowerInternal
public import SarnakK.AnalyticKUnconditional
public import HeckeSkeleton.ExplicitHeckeFunctionalEquation
public import HeckeGeneral.Bridge.ChallengeCoefficients

/-!
# The all-character Hecke equation over arbitrary number fields

Only the explicit functional equation, local parameter and conductor
identities, and the coefficient bridge enter from the pinned Hecke source.
The lower half of the argument uses the all-fields Dedekind extension.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open HeckeGeneral.Arithmetic HeckeGeneral.Bridge HeckeGeneral.Analysis
open HeckeGeneral.Characters (heckeNormTwist heckeNormTwist_apply heckeRadialParameter
  TrivialAtDepth finiteConductor primeExponents_finiteConductor
  conductorExponents_apply trivialAtDepth_localConductorExponent localConductorExponent_le
  primeCoefficient)
open HeckeSkeleton.ExplicitHeckeFunctionalEquation
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem pinned_twist (K : Type) [Field K] [NumberField K] (t : ℝ) :
    IdelicPower (heckeNormTwist K t) t := by
  intro x
  exact heckeNormTwist_apply K t x

def pinnedParameters (χ : HeckeCharacter K) : InfinityType K :=
  ⟨fun v => heckeRadialParameter K v χ,heckeArchWeight K χ⟩

theorem pinned_radial (χ : HeckeCharacter K) : (pinnedParameters χ).LocalRadial χ := by
  intro v u hp hi
  have h := (fltArchConditions_heckeParameters K χ).1 v u hp hi
  rw [fltArchLocalChar_coe,fltIdeleNorm_archUnitHom] at h
  exact h

theorem pinned_angular (χ : HeckeCharacter K) : (pinnedParameters χ).LocalAngular χ := by
  intro v u hu
  have h := (fltArchConditions_heckeParameters K χ).2.1 v u hu
  rw [fltArchLocalChar_coe] at h
  exact h

theorem pinned_depth (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    NormDepth χ v n ↔ TrivialAtDepth K χ v n := by
  cases n with
  | zero => exact unramifiedAt_iff_integral_units_ofAdicCompletion K χ v
  | succ n => rfl

theorem pinned_conductor (χ : HeckeCharacter K) :
    NormConductor χ (finiteConductor K χ).val := by
  refine ⟨nonZeroDivisors.coe_ne_zero (finiteConductor K χ),fun v => ?_⟩
  rw [← primeExponents_apply,primeExponents_finiteConductor,conductorExponents_apply]
  exact ⟨(pinned_depth χ v _).mpr (trivialAtDepth_localConductorExponent K χ v),
    fun n hn => localConductorExponent_le K χ v ((pinned_depth χ v n).mp hn)⟩

theorem pinned_prime (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    primeValue χ v = primeCoefficient K χ v :=
  primeValue_eq_primeCoefficient K χ v (IsUnramifiedAt χ v)
    (unramifiedAt_iff_integral_units_ofAdicCompletion K χ v)

theorem pinned_coefficient (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) :
    coeff χ J = idealCoefficient (primeCoefficient K χ) J := by
  unfold coeff
  simp_rw [pinned_prime]
  exact normalizedFactors_coefficient_eq K (primeCoefficient K χ) J

theorem pinned_sum (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    heckeContinuation K χ s = ∑' J, idealTerm χ s J := by
  rw [heckeContinuation_eq_series K χ hs]
  simp only [idealTerm,pinned_coefficient]
  exact (hasSum_heckeIdealCoefficient_all K χ hs).tsum_eq.symm

theorem nonNormCompletedEquation (K : Type) [Field K] [NumberField K] :
    NonNormCompletedEquation K := by
  intro χ hn
  have hx : ∀ t : ℝ, χ ≠ heckeNormTwist K t :=
    fun t h => hn t (h.symm ▸ pinned_twist K t)
  obtain ⟨ε,Λ,Λd,_,hε,hd,_,hb,_,hs,hsd,he⟩ :=
    exists_completed_functionalEquation_explicitScale_of_nonNorm K χ hx
  refine ⟨pinnedParameters χ,(finiteConductor K χ).val,ε,Λ,Λd,
    pinned_radial χ,pinned_angular χ,pinned_conductor χ,hε,hd,hb (-3/2) 4,?_,?_,he⟩
  · intro s hz
    rw [hs s (by linarith),pinned_sum χ hz]
    rfl
  intro s hz
  rw [hsd s (by linarith),pinned_sum χ⁻¹ hz,canonicalHeckeGammaProfile_inv]
  rfl

theorem nonNormEquation (K : Type) [Field K] [NumberField K] : NonNormEquation K :=
  (nonNormCompletedEquation K).equation

theorem completedHecke (K : Type) [Field K] [NumberField K] : CompletedHecke K :=
  (nonNormEquation K).all_completed

theorem unconditional_conductor (K : Type) [Field K] [NumberField K] : ConductorEstimate K :=
  (completedHecke K).unconditional_conductor

theorem unconditional_disk_growth (K : Type) [Field K] [NumberField K] :
    NormAlternative K ∧ BroadGrowth K := (completedHecke K).unconditional_growth

theorem zeroFree_iff_hypothesis (K : Type) [Field K] [NumberField K] :
    ZeroFreeGerms K ↔ Hypothesis K :=
  (hypothesis_iff_zeroFree (completedHecke K) (dedekindEquation K).trivial).symm

open PrimeTransfer PrimeClasses OrdinaryLaw
open Malcev MarkWave WeightedDescent.Harmonic
open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod

theorem both_of_comparisons_analytic (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_comparisons_nonNorm hi hv hd (nonNormEquation K) hg

theorem uniform_of_comparisons_analytic (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntrinsicCentralEstimate e s)
    (hg : Hypothesis K → ∀ e : Coordinates K, ComparisonWindows e)
    (hzero : ZeroFreeGerms K) : ∀ e : Coordinates K, UniformSarnak e :=
  uniform_of_comparisons_nonNorm hi hv hd (nonNormEquation K) hg hzero

open MarkGraph

theorem both_of_arithmetic_sources (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_sources hi hv hd (nonNormCompletedEquation K) (dedekindEquation K)

theorem chowla_sarnak_of_arithmetic_sources (hi : FilteredInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), MalcevCentralEstimate e s)
    (hzero : ZeroFreeGerms K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) :=
  chowla_sarnak_of_sources hi hv hd (nonNormCompletedEquation K) (dedekindEquation K) hzero

end SarnakK.Hecke
