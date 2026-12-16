module

public import SarnakK.CharBridgeNumerator

/-! # Holomorphic continuation of the Liouville twist with omitted prime ideals -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def removeFactors (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :=
  ∏ p ∈ S, (1 + idealTerm χ s p.asIdeal)

theorem removeFactors_diff (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (removeFactors χ S) :=
  Differentiable.fun_finsetProd (fun p _ => (idealTerm_diff χ p.asIdeal).const_add _)

theorem removeFactors_le (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : 0 ≤ s.re) : ‖removeFactors χ S s‖ ≤ (2:ℝ)^S.card := by
  rw [removeFactors,norm_prod,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) ?_
  intro p _
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith [idealTerm_norm_le_one χ hs p.asIdeal]

def Regularized.invL (D : Regularized χ) (s : ℂ) := poleFactor D.pole s / D.F s

theorem Regularized.invL_eq (D : Regularized χ) {s : ℂ} (hs : 1 < s.re) :
    D.invL s = (D.f s)⁻¹ := by
  have hf : D.f s * poleFactor D.pole s ≠ 0 := by
    rw [← D.normalized s hs]
    exact D.free s (by linarith)
  rw [invL,D.normalized s hs]
  have hp := right_ne_zero_of_mul hf
  have hn := D.nonzero s hs
  field_simp

theorem Regularized.invL_diff (D : Regularized χ) {s : ℂ} (hs : 7/8 < s.re) :
    DifferentiableAt ℂ D.invL s := by
  have hp : Differentiable ℂ (poleFactor D.pole) := by
    cases D.pole with
    | none => exact differentiable_const _
    | some p => exact differentiable_id.sub_const _
  exact (hp s).div (D.entire s) (D.free s hs)

def Regularized.signedSeries (D : Regularized χ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) := removeFactors χ S s * squareSeries χ s * D.invL s

theorem Regularized.signedSeries_diff (D : Regularized χ) (H : Hypothesis K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 7/8 < s.re) :
    DifferentiableAt ℂ (D.signedSeries S) s :=
  ((removeFactors_diff χ S s).mul (squareSeries_diff H χ hs)).mul (D.invL_diff hs)

theorem Regularized.signedSeries_hasSum (D : Regularized χ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    HasSum (sift S (signedTerm χ s)) (D.signedSeries S s) := by
  have h := sift_hasSum S (signedTerm_mul χ s) (D.signed_summable hs).hasSum
  have he (p : HeightOneSpectrum (𝓞 K)) :
      1 - signedTerm χ s p.asIdeal = 1 + idealTerm χ s p.asIdeal := by
    rw [signedTerm,idealSign_prime,neg_one_mul,sub_neg_eq_add]
  simp_rw [he] at h
  rw [signedSeries,D.invL_eq hs,← D.signed_product hs,
    mul_assoc,mul_assoc,mul_inv_cancel₀ (D.nonzero s hs),mul_one]
  exact h

end SarnakK.Hecke
