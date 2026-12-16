module

public import SarnakK.TwistComparison

/-!
# Counting Fourier modes without a countability hypothesis
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {f : Ω → ℝ} {a : ℝ}

theorem count_int (h : Summable f) : Integrable f Measure.count :=
  integrable_count_iff.mpr h.norm

theorem count_sum (h : HasSum f a) : ∫ x, f x ∂Measure.count = a := by
  have hi := count_int h.summable
  rw [Measure.count] at hi ⊢
  rw [integral_sum_measure hi]
  simpa only [integral_dirac] using h.tsum_eq

theorem count_le {g : Ω → ℝ} (hf : Summable f)
    (h : ∀ i, 0 ≤ g i) (h' : ∀ i, g i ≤ f i) :
    Integrable g Measure.count ∧ (∫ x, g x ∂Measure.count) ≤ ∑' x, f x := by
  have hg := Summable.of_nonneg_of_le h h' hf
  exact ⟨count_int hg,(count_sum hg.hasSum).trans_le (hg.tsum_le_tsum h' hf)⟩

end SarnakK.Frequency
