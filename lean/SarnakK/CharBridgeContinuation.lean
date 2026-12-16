module

public import SarnakK.CharBridgeIdelic

/-!
# Reducing the exceptional pole alternative to non-norm continuation

The external source is Rogerhu12/hecke-seven-eighths at commit
c77efa9237c4635ed61933fbca98722c359c984a. The inputs to
`NonNormContinuation.of_canonical` match the following declarations.

* `src/HeckeGeneral/Characters/IdeleNormContinuity.lean`, lines 130–133,
  `heckeNormTwist_apply` gives the negative log of the product modulus.
* `src/HeckeGeneral/Bridge/ChallengeCoefficients.lean`, lines 28–106,
  `hasSum_heckeIdealCoefficient_all` gives the sum on all integral ideals.
  The coefficient identification uses exactly the two local equalities
  `hp` and `hc` in `src/Solution/HeckeSevenEighthsSolution.lean`, lines 65–77.
* `src/HeckeGeneral/Analysis/HeckeContinuation.lean`, lines 52–104,
  `exists_entire_heckeContinuation` gives the last input for the same series.

The field is in universe zero. The cited theorem allows all continuous
unitary characters and requires only exclusion of the norm twists. We
record the citation as a proposition without declaring a proof constant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField

/-- Entire continuation of the unitary Hecke series outside the norm family. -/
def NonNormContinuation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K, (∀ t : ℝ, ¬IdelicPower χ t) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ s : ℂ, 1 < s.re → HasSum (idealTerm χ s) (E s)

variable {K : Type} [Field K] [NumberField K]

theorem NonNormContinuation.of_canonical
    (twist : ℝ → HeckeCharacter K) (series : HeckeCharacter K → ℂ → ℂ)
    (ht : ∀ t, IdelicPower (twist t) t)
    (hs : ∀ χ s, 1 < s.re → HasSum (idealTerm χ s) (series χ s))
    (he : ∀ χ, (∀ t, χ ≠ twist t) →
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s, 1 < s.re → L s = series χ s) :
    NonNormContinuation K := by
  intro χ hn
  obtain ⟨L, hL, h⟩ := he χ (fun t h => hn t (h.symm ▸ ht t))
  refine ⟨L, hL, fun s hp => ?_⟩
  rw [h s hp]
  exact hs χ s hp

theorem NonNormContinuation.norm_alternative (hn : NonNormContinuation K) :
    NormAlternative K := by
  intro χ
  by_cases h : ∃ t, IdelicPower χ t
  · obtain ⟨t, ht⟩ := h
    exact Or.inl ⟨t, ht.coefficient⟩
  · exact Or.inr (hn χ (not_exists.mp h))

end SarnakK.Hecke