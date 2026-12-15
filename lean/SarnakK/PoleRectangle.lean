module

public import SarnakK.HeckeContour

/-!
# A single pole inside an axis-aligned rectangle

Use the principal logarithm on the lower, right and upper sides.
On the left side the logarithm of the negative argument has the
same derivative. The two changes of branch each contribute πi.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set

private theorem log_segment (f : ℝ → ℂ) (v : ℂ) (hf : ∀ x, HasDerivAt f v x)
    (hs : ∀ x, f x ∈ slitPlane) (a b : ℝ) :
    v * (∫ x in a..b, (f x)⁻¹) = log (f b) - log (f a) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (f t)) ?_ ?_
  · intro x _
    simpa only [div_eq_mul_inv] using (hf x).clog_real (hs x)
  · have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have hi : Continuous (fun x => (f x)⁻¹) := hfc.inv₀ fun x => slitPlane_ne_zero (hs x)
    exact (continuous_const.mul hi).intervalIntegrable _ _

theorem pole_rectangle {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    (∫ x in a..b, horizontal (fun z => (z-p)⁻¹) c x) -
    (∫ x in a..b, horizontal (fun z => (z-p)⁻¹) d x) +
    I * (∫ y in c..d, vertical (fun z => (z-p)⁻¹) b y) -
    I * (∫ y in c..d, vertical (fun z => (z-p)⁻¹) a y) = 2 * Real.pi * I := by
  let Z := fun x y : ℝ => (x : ℂ) + y * I - p
  have hre (x y : ℝ) : (Z x y).re = x - p.re := by simp [Z]
  have him (x y : ℝ) : (Z x y).im = y - p.im := by simp [Z]
  have he (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have hv (x y : ℝ) : HasDerivAt (Z x) I y := by
    simpa only [one_mul] using (((he y).mul_const I).const_add (x : ℂ)).sub_const p
  have hH (t : ℝ) (ht : t ≠ p.im) :
      (∫ x in a..b, horizontal (fun z => (z-p)⁻¹) t x) = log (Z b t) - log (Z a t) := by
    have hs (x : ℝ) : Z x t ∈ slitPlane :=
      mem_slitPlane_iff.mpr (.inr (by rw [him]; exact sub_ne_zero.mpr ht))
    have h := log_segment (fun x => Z x t) 1
      (fun x => ((he x).add_const ((t : ℂ) * I)).sub_const p) hs a b
    rw [one_mul] at h
    exact h
  have hR : I * (∫ y in c..d, vertical (fun z => (z-p)⁻¹) b y) =
      log (Z b d) - log (Z b c) := by
    exact log_segment (Z b) I (hv b)
      (fun y => mem_slitPlane_iff.mpr (.inl (by rw [hre]; exact sub_pos.mpr hb))) c d
  have hL : I * (∫ y in c..d, vertical (fun z => (z-p)⁻¹) a y) =
      log (-(Z a d)) - log (-(Z a c)) := by
    have hs (y : ℝ) : -(Z a y) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (.inl (by rw [neg_re, hre]; linarith))
    have h := log_segment (fun y => -(Z a y)) (-I) (fun y => (hv a y).neg) hs c d
    simp only [inv_neg, intervalIntegral.integral_neg, neg_mul_neg] at h
    exact h
  have hup : log (-(Z a d)) = log (Z a d) - Real.pi * I := by
    have hy : 0 < (Z a d).im := by rw [him]; exact sub_pos.mpr hd
    simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hy, ofReal_sub]
    ring
  have hlo : log (-(Z a c)) = log (Z a c) + Real.pi * I := by
    have hy : (Z a c).im < 0 := by rw [him]; exact sub_neg.mpr hc
    simp only [Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hy, ofReal_add]
    ring
  rw [hH c hc.ne, hH d hd.ne', hR, hL, hup, hlo]
  ring

end SarnakK.Hecke
