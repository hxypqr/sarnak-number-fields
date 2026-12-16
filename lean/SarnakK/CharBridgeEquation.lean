module

public import SarnakK.CharBridgeStripPower
public import SarnakK.CharBridgeUniformRight
public import SarnakK.CharBridgeConductorIdeal
public import SarnakK.CharBridgeArchType
public import SarnakK.CharBridgeGammaDual

/-! # Non-norm Hecke continuation and the explicit functional equation -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


/-- Absolute discriminant times norm of the finite conductor. -/
def conductorScale (f : Ideal (𝓞 K)) : ℝ :=
  ((NumberField.discr K).natAbs : ℝ) * (Ideal.absNorm f : ℝ)

/-- External theorem in the non-norm case. The quadratic growth constants can
depend arbitrarily on the character. The reflected series is used only on
the left of zero, where it is absolutely convergent.

Pinned source Rogerhu12/hecke-seven-eighths,
c77efa9237c4635ed61933fbca98722c359c984a. Coordinates relative to src.

* HeckeSkeleton/HeckeGammaReciprocal.lean, lines 114–124,
  `exists_uncompleted_functionalEquation_left_of_one`, restricted to Re < 0.
* HeckeSkeleton/HeckeUniformStripGrowth.lean, lines 102–109,
  `heckeContinuation_quadratic_strip_growth`, applied at the actual parameters
  and endpoints -3/2 and 4. This use does not invoke the fixed-type theorem.
* HeckeGeneral/Analysis/HeckeContinuation.lean, lines 159–169,
  and HeckeGeneral/Bridge/ChallengeCoefficients.lean, lines 28–106.
  See also `NonNormContinuation` for the coefficient identifications.
* HeckeGeneral/Analysis/HeckeFunctionalEquation.lean, lines 61–88,
  `canonicalHeckeGammaProfile_inv`. The parameters are the local frequencies
  of HeckeGeneral/Bridge/FLTInfinityParameters.lean, lines 69–130 and 213–230.
  In mixed coordinates the radial flow is exp(r) at one place and the
  rotation is exp(ir) at one complex place.
* HeckeSkeleton/ExplicitHeckeFunctionalEquation.lean, lines 29–30,
  and HeckeGeneral/Characters/LocalConductor.lean, lines 70–74 and 109–156.
  A local uniformizer has multiplicative valuation exp(-1) and normalized
  absolute value one over the residue cardinality.
-/
def NonNormEquation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K, (∀ t : ℝ, ¬IdelicPower χ t) →
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ε : ℂ) (L : ℂ → ℂ),
      P.Parameters χ ∧ ConductorIdeal χ f ∧ ‖ε‖ = 1 ∧ 0 < conductorScale f ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasSum (idealTerm χ s) (L s)) ∧
      QuadraticStrip L ∧
      ∀ s : ℂ, s.re < 0 →
        L s = ((P.profile s)⁻¹ * P.dual.profile (1-s) *
          (∑' J, idealTerm χ⁻¹ (1-s) J)) / (ε * (conductorScale f : ℂ)^(s-1/2))

theorem NonNormEquation.continuation (h : NonNormEquation K) :
    NonNormContinuation K := by
  intro χ hn
  obtain ⟨_,_,_,L,_,_,_,_,hd,hs,_⟩ := h χ hn
  exact ⟨L,hd,hs⟩

theorem NonNormEquation.alternative (h : NonNormEquation K) :
    NormAlternative K := h.continuation.norm_alternative

end SarnakK.Hecke