module

public import SarnakK.MellinRadial
public import SarnakK.HeckeRegular

/-!
# Fourth-order decay with an explicit constant on the whole strip

The size of each radial derivative is measured at the two endpoints
of the strip. Both endpoint integrals are finite by compact support.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set
open scoped ContDiff

def envelope (f : ℝ → ℂ) (a x : ℝ) := ‖(x : ℂ) ^ ((a : ℂ) - 1) • f x‖

def stripMass (f : ℝ → ℂ) : ℝ :=
  ∫ x in Ioi 0, envelope f sigma₀ x + envelope f 2 x

theorem stripMass_nonneg (f : ℝ → ℂ) : 0 ≤ stripMass f :=
  integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem mellin_strip {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) {z : ℂ} (hz : z.re ∈ Icc sigma₀ 2) :
    ‖mellin f z‖ ≤ stripMass f := by
  have hi (a : ℝ) : IntegrableOn (envelope f a) (Ioi 0) :=
    (mellin_positive_support hr hf hs (a : ℂ)).1.norm
  refine norm_integral_le_of_norm_le ((hi sigma₀).add (hi 2)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have h : 0 < x := hx
  change ‖(x : ℂ) ^ (z - 1) • f x‖ ≤ envelope f sigma₀ x + envelope f 2 x
  simp only [envelope, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rcases le_total x 1 with hl | hl
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge h hl (sub_le_sub_right hz.1 _)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hl (sub_le_sub_right hz.2 _)) (norm_nonneg _)

def mellinCost (f : ℝ → ℂ) := 2 * (stripMass f + stripMass (radial^[4] f))

theorem mellinCost_nonneg (f : ℝ → ℂ) : 0 ≤ mellinCost f :=
  mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg (stripMass_nonneg _) (stripMass_nonneg _))

theorem mellin_fourth {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (z : ℂ) (hz : z.re ∈ Icc sigma₀ 2) :
    ‖mellin f z‖ * (1 + z.im ^ 2) ^ 2 ≤ mellinCost f := by
  have hn : z ≠ 0 := by
    intro he
    have h := hz.1
    rw [he, Complex.zero_re] at h
    norm_num [sigma₀] at h
  obtain ⟨hd,hs',he⟩ := mellin_iterate hr hf hs 4
  have h0 := mellin_strip hr hf.continuous hs hz
  have h4 := mellin_strip hr hd.continuous hs' hz
  rw [he _ hn, norm_mul, norm_pow, norm_neg] at h4
  have hsq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
  have ha : (1 + z.im ^ 2) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 4) := by
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z.im ^ 2)
      (add_le_add le_rfl hsq) 2).trans ?_
    nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
  unfold mellinCost
  refine (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_
  nlinarith only [h0,h4]

end SarnakK.Hecke
