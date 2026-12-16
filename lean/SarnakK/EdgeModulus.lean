module

public import SarnakK.CharBridgeKernel

/-!
# A mass-one convolution preserves a uniform translation bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [SecondCountableTopology G]

omit [IsProbabilityMeasure μ] in
theorem blend_modulus {k : C(G,ℂ)} (hk : Kernel μ k)
    {E : ℝ} (a : G) (h : ∀ t, ‖k t - k (a*t)‖ ≤ E) (t : G) :
    ‖blend μ k k t‖ ≤ ‖blend μ k k (a*t)‖ + E := by
  refine sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ?_)
  let f (w z : G) := k z * k (z⁻¹*w)
  have hi (w : G) : Integrable (f w) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  have hj : Integrable (fun z => ‖k z‖*E) μ :=
    (k.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ‖(∫ z, f t z ∂μ) - (∫ z, f (a*t) z ∂μ)‖ ≤ E
  rw [← integral_sub (hi t) (hi (a*t))]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hj
    (Filter.Eventually.of_forall fun z => ?_)).trans_eq ?_)
  · exact (show ‖f t z - f (a*t) z‖ ≤ ‖k z‖ * E by
      unfold f
      rw [← mul_sub,norm_mul,mul_left_comm z⁻¹ a t]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  · rw [integral_mul_const,hk.mass,one_mul]

end SarnakK.Frequency
