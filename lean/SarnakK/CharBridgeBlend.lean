module

public import SarnakK.CharBridgeSpread

/-! # Convolution and the Fourier multiplier of a translated probability -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [SecondCountableTopology G] [T2Space G]

def blend (k f : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x => ∫ y, k y * f (y⁻¹*x) ∂μ, by
    have hc : Continuous (Function.uncurry (fun x y => k y * f (y⁻¹*x))) := by
      unfold Function.uncurry
      fun_prop
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=μ) hc isCompact_univ⟩

omit [IsProbabilityMeasure μ] in
theorem coeff_blend (k f : C(G, ℂ)) (χ : G →ₜ* Circle) :
    coeff μ (blend μ k f) χ = coeff μ k χ * coeff μ f χ := by
  have hi : Integrable (Function.uncurry
      (fun x y => conj (χ x : ℂ) * (k y * f (y⁻¹*x)))) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry
    fun_prop
  change (∫ x, conj (χ x : ℂ) * (∫ y, k y * f (y⁻¹*x) ∂μ) ∂μ) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  conv_rhs => rw [coeff,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp_rw [mul_left_comm _ (k y) _,integral_const_mul,coeff_translated]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.IsHaarMeasure] [SecondCountableTopology G] [T2Space G] in
theorem coeff_unit {k : C(G, ℂ)} (hk : (∫ y, ‖k y‖ ∂μ) = 1) (χ : G →ₜ* Circle) :
    ‖coeff μ k χ‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul,RCLike.norm_conj,Circle.norm_coe,one_mul]
  exact hk

end SarnakK.CompactFourier
