module

public import SarnakK.AnalyticKTransform

/-! # Reduction to an explicit real-variable theta inversion identity -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The arithmetic input with the trivial character normalized. The function
in the identity is fixed by the ideal coefficients and explicit archimedean
Gaussian kernels. No auxiliary regularity, growth, convergence, or analytic
continuation is assumed. -/
def ThetaInversion (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K,
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ρ : Option ℝ) (c d ε : ℂ),
      P.Parameters χ ∧ ConductorIdeal χ f ∧ ‖ε‖ = 1 ∧
      (∀ t, ρ = some t → IdelicPower χ t) ∧
      (ρ = none → c = 0 ∧ d = 0) ∧
      (χ = 1 → ρ = some 0 ∧ P = ⟨0,0⟩) ∧
      ThetaTransform χ P (conductorScale f) ρ c d ε

theorem ThetaInversion.theta (h : ThetaInversion K) : HeckeTheta K := by
  intro χ
  obtain ⟨P,f,ρ,c,d,ε,hP,hf,hε,hρ,hc,_,ht⟩ := h χ
  have hq := hf.scale_pos
  refine ⟨P,f,ρ,thetaPair hq hε ht,hP,hf,hε,rfl,hρ,fun h₀ =>
    ⟨(hc h₀).1,(hc h₀).2⟩,fun s hs => ⟨idealTheta_mellin χ P hq _ _ hs,?_⟩⟩
  rw [← sub_neg_eq_add]
  exact idealTheta_mellin χ⁻¹ P.dual hq _ _ hs

theorem ThetaInversion.completed (h : ThetaInversion K) : CompletedHecke K :=
  h.theta.completed

/-- At the trivial character both poles occur in the completed numerator.
The profile here is the usual product of Dedekind archimedean factors. -/
theorem ThetaInversion.trivial (h : ThetaInversion K) :
    ∃ (q : ℝ) (Ξ : ℂ → ℂ), 0 < q ∧ Differentiable ℂ Ξ ∧ ∀ s : ℂ, 1 < s.re →
      Ξ s = completedSeries (1 : HeckeCharacter K) (⟨0,0⟩ : InfinityType K) q (some 0) s := by
  obtain ⟨P,f,ρ,c,d,ε,_,hf,hε,_,_,hn,ht⟩ := h 1
  obtain ⟨rfl,rfl⟩ := hn rfl
  have hq := hf.scale_pos
  let T := thetaPair hq hε ht
  refine ⟨conductorScale f,thetaNumerator T (some 0),hq,thetaNumerator_entire T _,fun s hs => ?_⟩
  have hk : T.k = 1 := rfl
  have ha : T.k < (s - twistShift (some 0)).re := by
    rw [hk,sub_re,twistShift_re,sub_zero]
    exact hs
  rw [thetaNumerator_eq (ρ := some 0) hk (fun h => nomatch h) (.inr hs),← (T.hasMellin ha).2,
    completedSeries]
  exact congrArg (fun z => z * completionPoles (some 0) s)
    (idealTheta_mellin (1 : HeckeCharacter K) ⟨0,0⟩ hq (twistShift (some 0)) c hs)

end SarnakK.Hecke
