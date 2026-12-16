module

public import SarnakK.AnalyticKDepth
public import SarnakK.AnalyticKLocal
public import SarnakK.AnalyticKClassical

/-!
# The non-norm input from a strip-bounded completed equation

We use the specialization to the half-plane of absolute convergence of
`exists_completed_functionalEquation_explicitScale_of_nonNorm` in
Rogerhu12/hecke-seven-eighths, c77efa9237c4635ed61933fbca98722c359c984a,
`src/HeckeSkeleton/ExplicitHeckeFunctionalEquation.lean` 29–45. All further
references are relative to `src/HeckeGeneral` at the same revision.

* The local parameter and conductor identifications are proved in
  `AnalyticKLocal` and `AnalyticKDepth`. The excluded twists are the ones in
  `Characters/IdeleNormContinuity.lean` 129–133.
* The profile uses the complex casts of `Analysis/HeckeContinuation.lean`
  38–45. Its dual uses `Analysis/HeckeFunctionalEquation.lean` 74–89.
* The values on the right come from `heckeContinuation_eq_series` and
  `Bridge/ChallengeCoefficients.lean` 28–106, with the coefficient
  identifications in `src/Solution/HeckeSevenEighthsSolution.lean` 65–77.

The source is an explicit hypothesis here. The deduction does not assume a
continuation of the uncompleted function or its growth in a strip.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def InfinityType.localProduct (P : InfinityType K) (s : ℂ) : ℂ :=
  ∏ v : InfinitePlace K, if v.IsReal then
    Gammaℝ (s + P.τ v * I + (((P.m v).natAbs % 2 : ℕ) : ℂ))
  else Gammaℂ (s + P.τ v * I + ((P.m v).natAbs : ℂ) / 2)

theorem InfinityType.localProduct_eq (P : InfinityType K) (s : ℂ) :
    P.localProduct s = P.profile s := by
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : v.IsReal <;>
    simp only [InfinityType.factor,InfinityType.argument,InfinityType.offset,hv,
      ite_true,ite_false,ofReal_div,ofReal_natCast,ofReal_ofNat]

/-- Only the original completion needs a holomorphy or boundedness hypothesis.
No strip constants have to be uniform over the characters. -/
def NonNormCompletedEquation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K, (∀ t : ℝ, ¬IdelicPower χ t) →
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ε : ℂ) (Λ Λd : ℂ → ℂ),
      P.LocalRadial χ ∧ P.LocalAngular χ ∧ NormConductor χ f ∧ ‖ε‖ = 1 ∧
      Differentiable ℂ Λ ∧ (∃ A : ℝ, ∀ s : ℂ, -3/2 ≤ s.re → s.re ≤ 4 → ‖Λ s‖ ≤ A) ∧
      (∀ s : ℂ, 1 < s.re → Λ s = P.localProduct s * (∑' J, idealTerm χ s J)) ∧
      (∀ s : ℂ, 1 < s.re → Λd s = P.dual.localProduct s * (∑' J, idealTerm χ⁻¹ s J)) ∧
      ∀ s : ℂ, Λd (1-s) = ε * (conductorScale f : ℂ)^(s-1/2) * Λ s

theorem NonNormCompletedEquation.equation (h : NonNormCompletedEquation K) :
    NonNormEquation K := by
  intro χ hn
  obtain ⟨P,f,ε,Λ,Λd,hr,ha,hf,hε,hd,⟨A,hA⟩,hs,hsd,he⟩ := h χ hn
  have hc := (norm_conductor_iff χ f).mp hf
  have hΛ : QuadraticStrip Λ := by
    refine ⟨max A 0,0,le_max_right _ _,le_rfl,fun s h => ?_⟩
    rw [zero_mul,Real.exp_zero,mul_one]
    exact (hA s h.1.le h.2.le).trans (le_max_left _ _)
  refine ⟨P,f,ε,fun s => (P.profile s)⁻¹ * Λ s,.of_local hr ha,hc,hε,hc.scale_pos,
    P.inv_entire.mul hd,?_,P.quadratic_profile.strip.mul hΛ,?_⟩
  · intro s h
    change HasSum (idealTerm χ s) ((P.profile s)⁻¹ * Λ s)
    rw [hs s h,P.localProduct_eq,inv_mul_cancel_left₀ (P.profile_ne_zero_right h)]
    exact (ideal_term_summable χ h).hasSum
  intro s h
  have hx := he s
  rw [hsd (1-s) (by rw [sub_re,one_re]; linarith),P.dual.localProduct_eq] at hx
  have hnε : ε ≠ 0 := norm_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero)
  have hq : (conductorScale f : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.scale_pos.ne'
  apply (eq_div_iff (mul_ne_zero hnε (cpow_ne_zero_iff.mpr (.inl hq)))).mpr
  rw [mul_assoc (P.profile s)⁻¹ (P.dual.profile (1-s)),hx]
  ring

theorem NonNormCompletedEquation.with_zeta (h : NonNormCompletedEquation K)
    (hz : DedekindEquation K) : CompletedHecke K := h.equation.with_zeta hz

end SarnakK.Hecke
