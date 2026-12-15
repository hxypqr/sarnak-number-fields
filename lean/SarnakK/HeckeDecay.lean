module

public import SarnakK.HeckeContour

/-!
# An integrable majorant on a vertical strip

Quadratic decay gives both the limiting horizontal estimate and absolute
convergence at the vertical edges. The constant in the estimate for the
shifted integral uses the exponent of the left edge.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology

theorem integrable_vertical {g : ℂ → ℂ} {a C : ℝ}
    (hc : ∀ z : ℂ, z.re = a → ContinuousAt g z)
    (h : ∀ y, ‖vertical g a y‖ ≤ C * (1 + y ^ 2)⁻¹) :
    Integrable (vertical g a) ∧ ‖∫ y, vertical g a y‖ ≤ C * Real.pi := by
  have hc' : Continuous (vertical g a) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hj : Continuous (fun t : ℝ => (a : ℂ) + t * I) := by fun_prop
    change ContinuousAt (g ∘ (fun t : ℝ => (a : ℂ) + t * I)) y
    exact ContinuousAt.comp (hc _ (by simp)) hj.continuousAt
  have hi := integrable_inv_one_add_sq.const_mul C
  refine ⟨hi.mono' hc'.aestronglyMeasurable (Eventually.of_forall h),?_⟩
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall h)).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem decay_to_zero (C : ℝ) :
    Tendsto (fun T : ℝ => C * (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro t
    change t ≤ 1 + t ^ 2
    nlinarith [sq_nonneg (t - 1 / 2)]
  simpa using (tendsto_inv_atTop_zero.comp ht).const_mul C

theorem shift_with_decay {g : ℂ → ℂ} {a b A X : ℝ}
    (ha : 7 / 8 < a) (hab : a ≤ b) (hA : 0 ≤ A) (hX : 1 ≤ X)
    (hg : ∀ z : ℂ, 7 / 8 < z.re → DifferentiableAt ℂ g z)
    (h : ∀ z : ℂ, z.re ∈ Icc a b →
      ‖g z‖ ≤ A * X ^ z.re * (1 + z.im ^ 2)⁻¹) :
    Integrable (vertical g a) ∧ Integrable (vertical g b) ∧
    (∫ y, vertical g b y) = (∫ y, vertical g a y) ∧
    ‖∫ y, vertical g b y‖ ≤ A * X ^ a * Real.pi := by
  have hb := ha.trans_le hab
  have hv (x : ℝ) (hx : x ∈ Icc a b) :
      Integrable (vertical g x) ∧ ‖∫ y, vertical g x y‖ ≤ A * X ^ x * Real.pi := by
    refine integrable_vertical (fun z hz =>
      (hg z (hz.symm ▸ ha.trans_le hx.1)).continuousAt) ?_
    intro y
    simpa [vertical] using h ((x : ℂ) + y * I) (by simpa using hx)
  obtain ⟨hl,hle⟩ := hv a ⟨le_rfl,hab⟩
  have hr := (hv b ⟨hab,le_rfl⟩).1
  have hh (y x : ℝ) (hx : x ∈ uIcc a b) :
      ‖horizontal g y x‖ ≤ A * X ^ b * (1 + y ^ 2)⁻¹ := by
    rw [uIcc_of_le hab] at hx
    have ht : ‖horizontal g y x‖ ≤ A * X ^ x * (1 + y ^ 2)⁻¹ := by
      simpa [horizontal] using h ((x : ℂ) + y * I) (by simpa using hx)
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hx.2) hA)
      (by positivity))
  have he := shift_regular g ha hb hg hl hr _ (decay_to_zero (A * X ^ b))
    (Eventually.of_forall fun T x hx => ⟨by simpa using hh (-T) x hx,hh T x hx⟩)
  exact ⟨hl,hr,he,he.symm ▸ hle⟩

end SarnakK.Hecke
