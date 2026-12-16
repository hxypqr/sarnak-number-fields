module

public import SarnakK.PrimeExpansion

/-!
# Positivity of the constant angular coefficient

The unit sum contains the identity term. At radius one this gives a
positive value at the identity class, hence positive Haar integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

private theorem re_le_trivial_period (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    (h0 : ∀ u, 0 ≤ (F u).re) (u : ↥(normOne K)) :
    (F u).re ≤ (twistedPeriod 1 F hF (QuotientGroup.mk u)).re := by
  have hw (z : ↥(normOne K)) :
      CompactFourier.wave (1 : ↥(normOne K) →ₜ* Circle)⁻¹ z = 1 := by
    rw [inv_one]
    rfl
  have hs := periodize_hasSum (CompactFourier.wave (1 : ↥(normOne K) →ₜ* Circle)⁻¹ * F)
    (hF.mul_left (f := fun z => CompactFourier.wave (1 : ↥(normOne K) →ₜ* Circle)⁻¹ z)) u
  have hs' : HasSum (fun e : (𝓞 K)ˣ => F (u * normUnits K e))
      (twistedPeriod 1 F hF (QuotientGroup.mk u)) := by
    refine hs.congr_fun fun e => ?_
    rw [ContinuousMap.mul_apply, hw, one_mul]
  have hl := le_hasSum (Complex.hasSum_re hs') 1 (fun e _ => h0 _)
  simpa only [map_one, mul_one] using hl

private theorem trivial_period_re_nonneg (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    (h0 : ∀ u, 0 ≤ (F u).re) (q : AngQuot K) : 0 ≤ (twistedPeriod 1 F hF q).re := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range q
  exact (h0 u).trans (re_le_trivial_period F hF h0 u)

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [μ.IsHaarMeasure]

private theorem trivial_coeff_re (F : C(AngQuot K, ℂ)) :
    (CompactFourier.coeff μ F 1).re = ∫ q, (F q).re ∂μ := by
  have hi : Integrable F μ :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, conj (1 : ℂ) * F q ∂μ).re = _
  simp only [map_one, one_mul]
  exact (Complex.reCLM.integral_comp_comm hi).symm

theorem radialCoeff_one_re_nonneg (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (h0 : ∀ z, 0 ≤ (W z).re) (t : ℝ) (ht : 0 < t) :
    0 ≤ (radialCoeff μ 1 W hW 1 t).re := by
  rw [radialCoeff, dite_eq_left ht, trivial_coeff_re]
  exact integral_nonneg (trivial_period_re_nonneg (radialSlice W t)
    (radialSlice_compact W hW ht) (fun u => h0 _))

theorem radialCoeff_one_re_pos (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (h0 : ∀ z, 0 ≤ (W z).re) (h1 : 0 < (W 1).re) :
    0 < (radialCoeff μ 1 W hW 1 1).re := by
  let F := radialSlice W 1
  have hf : HasCompactSupport F := radialSlice_compact W hW zero_lt_one
  have hf0 (u : ↥(normOne K)) : 0 ≤ (F u).re := h0 _
  let P := twistedPeriod 1 F hf
  have hp : 0 < (P (QuotientGroup.mk (1 : ↥(normOne K)))).re := by
    refine lt_of_lt_of_le ?_ (re_le_trivial_period F hf hf0 1)
    change 0 < (radialSlice W 1 1).re
    rw [radialSlice_apply, Real.one_rpow, one_smul]
    exact h1
  have hc : Continuous (fun q => (P q).re) := Complex.continuous_re.comp P.continuous
  rw [radialCoeff, dite_eq_left zero_lt_one, trivial_coeff_re]
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (trivial_period_re_nonneg F hf hf0) hp.ne'

end SarnakK.Hecke
