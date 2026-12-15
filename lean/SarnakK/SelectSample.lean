module

public import Mathlib

/-!
# Selecting one sample with a large correlation and small loss

The sample can be required to lie in any prescribed conull set. An
identically zero mean loss needs no positive tolerance in the conclusion.
-/

@[expose] public section
namespace SarnakK
open Filter MeasureTheory

theorem select_sample {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (v : Y → ℂ) (l : Y → ℝ)
    (hv : Integrable v μ) (hl : Integrable l μ) {Good : Y → Prop}
    (hb : ∀ᵐ y ∂μ, Good y ∧ ‖v y‖ ≤ 1) (hn : ∀ᵐ y ∂μ, 0 ≤ l y)
    {ε : ℝ} (hε : 0 < ε) (h : ε ≤ ‖∫ y, v y ∂μ‖) :
    ∃ y, Good y ∧ ε / 2 ≤ ‖v y‖ ∧ l y ≤ (4 / ε) * ∫ z, l z ∂μ := by
  by_contra hfail
  let L := ∫ z, l z ∂μ
  let B := (4 / ε) * L
  have hL : 0 ≤ L := integral_nonneg_of_ae hn
  have hB : 0 ≤ B := by unfold B; positivity
  have haux : ∀ᵐ y ∂μ, B * ‖v y‖ ≤ B * (ε / 2) + l y := by
    filter_upwards [hb, hn] with y hy hy0
    by_cases hs : ε / 2 ≤ ‖v y‖
    · have hcost : B < l y := lt_of_not_ge fun hc => hfail ⟨y, hy.1, hs, hc⟩
      exact ((mul_le_of_le_one_right hB hy.2).trans hcost.le).trans
        (le_add_of_nonneg_left (mul_nonneg hB (half_pos hε).le))
    · exact (mul_le_mul_of_nonneg_left (not_le.mp hs).le hB).trans
        (le_add_of_nonneg_right hy0)
  have hi := integral_mono_ae (hv.norm.const_mul B)
    ((integrable_const (μ := μ) (B * (ε / 2))).add hl) haux
  change (∫ y, B * ‖v y‖ ∂μ) ≤ ∫ y, B * (ε / 2) + l y ∂μ at hi
  rw [integral_const_mul, integral_add (integrable_const _) hl,
    integral_const, probReal_univ, one_smul] at hi
  have hv' : ‖∫ y, v y ∂μ‖ ≤ ∫ y, ‖v y‖ ∂μ := norm_integral_le_integral_norm _
  have hle : B * ε ≤ B * (ε / 2) + L :=
    (mul_le_mul_of_nonneg_left (h.trans hv') hB).trans hi
  have hid : B * ε = 4 * L := by
    unfold B
    rw [mul_right_comm, div_mul_cancel₀ _ hε.ne']
  have hz : L = 0 := by linarith only [hle, hid, hL]
  have hz' : ∀ᵐ y ∂μ, l y = 0 := (integral_eq_zero_iff_of_nonneg_ae hn hl).mp hz
  have hsmall : ∀ᵐ y ∂μ, ‖v y‖ ≤ ε / 2 := by
    filter_upwards [hb, hz'] with y hy hzero
    exact le_of_not_gt fun hlarge => hfail ⟨y, hy.1, hlarge.le, hzero.le.trans hB⟩
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (f := v) hsmall
  have hnorm' : ‖∫ y, v y ∂μ‖ ≤ ε / 2 := by simpa [measureReal_def] using hnorm
  exact (half_lt_self hε).not_ge (h.trans hnorm')

end SarnakK
