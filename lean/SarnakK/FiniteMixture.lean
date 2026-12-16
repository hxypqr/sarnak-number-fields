module

public import SarnakK.TimedResidue

/-!
# Averaging integrable real rows over a finite alphabet
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped BigOperators Classical

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [Fintype ι]

theorem integrable_rows (g : ι → X → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun y => 𝔼 i, g i y) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun i _ => hg i)).div_const _

theorem integral_rows (g : ι → X → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    (∫ y, 𝔼 i, g i y ∂μ) = 𝔼 i, ∫ y, g i y ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (f := g) (fun i _ => hg i)]

def unitMass (μ : Measure X) : Measure X := (μ Set.univ)⁻¹ • μ

theorem unitMass_prob [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ) :
    IsProbabilityMeasure (unitMass μ) := by
  have h0 : μ Set.univ ≠ 0 := (ENNReal.toReal_pos_iff.mp hm).1.ne'
  constructor
  rw [unitMass,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)]

theorem unitMass_ae {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂unitMass μ, P x := by
  rw [ae_iff] at h ⊢
  rw [unitMass,Measure.smul_apply,h,smul_zero]

theorem unitMass_integrable [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ)
    {f : X → ℝ} (h : Integrable f μ) : Integrable f (unitMass μ) := by
  have h0 : μ Set.univ ≠ 0 := (ENNReal.toReal_pos_iff.mp hm).1.ne'
  exact h.smul_measure (ENNReal.inv_ne_top.mpr h0)

theorem unitMass_integral (f : X → ℝ) :
    (∫ x, f x ∂unitMass μ) = (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ := by
  rw [unitMass,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,measureReal_def]

end SarnakK.OrdinaryLaw
