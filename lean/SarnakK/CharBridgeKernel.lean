module

public import SarnakK.CharBridgeBlend

/-! # Mass and support of a pair of smoothing kernels -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

structure Kernel (f : C(G, ℂ)) : Prop where
  one : (∫ x, f x ∂μ) = 1
  value : ∀ x, (‖f x‖:ℂ) = f x

variable {μ} {f : C(G, ℂ)}

omit [CommGroup G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.IsHaarMeasure] in
theorem Kernel.mass (h : Kernel μ f) : (∫ x, ‖f x‖ ∂μ) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [h.value,h.one]

variable [SecondCountableTopology G] [T2Space G]

omit [IsProbabilityMeasure μ] in
theorem Kernel.blend_self (h : Kernel μ f) : Kernel μ (blend μ f f) := by
  have h₀ (g : C(G, ℂ)) : coeff μ g 1 = ∫ x, g x ∂μ := by
    unfold coeff
    simp
  refine ⟨by rw [← h₀,coeff_blend,h₀,h.one,one_mul],?_⟩
  intro x
  have hn : 0 ≤ ∫ y, ‖f y‖ * ‖f (y⁻¹*x)‖ ∂μ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₁ : ((∫ y, ‖f y‖ * ‖f (y⁻¹*x)‖ ∂μ : ℝ) : ℂ) = blend μ f f x := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,h.value]
    rfl
  rw [← h₁,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

omit [IsProbabilityMeasure μ] in
theorem blend_witness {x : G} (hx : blend μ f f x ≠ 0) :
    ∃ y z : G, f y ≠ 0 ∧ f z ≠ 0 ∧ y*z = x := by
  by_contra h
  apply hx
  change (∫ y, f y * f (y⁻¹*x) ∂μ) = 0
  have hz (y : G) : f y * f (y⁻¹*x) = 0 := by
    by_cases hy : f y = 0
    · exact mul_eq_zero_of_left hy _
    · exact mul_eq_zero_of_right _ (by_contra fun hn => h ⟨y,_,hy,hn,mul_inv_cancel_left y x⟩)
  simp_rw [hz,integral_zero]

end SarnakK.CompactFourier
