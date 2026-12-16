module

public import Mathlib

/-!
# Positivity of the Mellin transform at one

At parameter one the Mellin weight is constant. The real part of the
integrand is nonnegative on the positive half-line, and its support
there contains an open neighbourhood of one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Set

variable {f : ℝ → ℂ}

theorem mellin_one_re_pos_of_hasCompactSupport (hf : Continuous f)
    (hs : HasCompactSupport f) (hn : ∀ x : ℝ, 0 < x → 0 ≤ (f x).re)
    (h1 : 0 < (f 1).re) : 0 < (mellin f 1).re := by
  have hi : IntegrableOn f (Ioi 0) volume :=
    (hf.integrable_of_hasCompactSupport (μ := volume) hs).integrableOn
  let g : ℝ → ℝ := fun x => (f x).re
  have hg : Continuous g := Complex.continuous_re.comp hf
  have hgi : IntegrableOn g (Ioi 0) volume := hi.re
  have hge : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x hx
  have he : (mellin f 1).re = ∫ x in Ioi (0 : ℝ), g x := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
    exact (integral_re (μ := volume.restrict (Ioi 0)) (f := f) hi).symm
  rw [he]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hge hgi).mpr
  exact IsOpen.measure_pos volume (hg.isOpen_support.inter isOpen_Ioi)
    ⟨1, h1.ne', zero_lt_one⟩

theorem mellin_one_re_pos {r R : ℝ} (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (hn : ∀ x : ℝ, 0 < x → 0 ≤ (f x).re)
    (h1 : 0 < (f 1).re) : 0 < (mellin f 1).re := by
  have hsub : Function.support f ⊆ Icc r R := fun x hx => hs x hx
  exact mellin_one_re_pos_of_hasCompactSupport hf
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub) hn h1

end SarnakK.Hecke
