module

public import SarnakK.ShiftPole
public import SarnakK.HeckeShiftBound

/-!
# Uniform error of the shifted simple pole

The pole has real part one. The constant in the integral bound is
independent of its imaginary part. Only the height past which the
horizontal estimate holds depends on that part.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology

variable {p : ℂ} {X W : ℝ} {w : ℂ → ℂ}

private theorem scale_bound (hx : 0 < X) {z : ℂ}
    (hw : ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    ‖scaleWeight X w z‖ ≤ W * X ^ z.re * (1 + z.im ^ 2)⁻¹ := by
  rw [scaleWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < 1 + z.im ^ 2), mul_comm (X ^ z.re), mul_right_comm]
  have ha : 1 + z.im ^ 2 ≤ (1 + z.im ^ 2) ^ 2 := by nlinarith [sq_nonneg (z.im ^ 2)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans hw) (by positivity)

private theorem pole_bound (hx : 0 < X) {z : ℂ}
    (hw : ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) (hz : 1 / 10 ≤ ‖z - p‖) :
    ‖poleIntegrand p (scaleWeight X w) z‖ ≤ 10 * W * X ^ z.re * (1 + z.im ^ 2)⁻¹ := by
  have hi : ‖(z - p)⁻¹‖ ≤ 10 := by
    rw [norm_inv, ← one_div, div_le_iff₀ (by linarith : 0 < ‖z - p‖)]
    linarith
  rw [poleIntegrand, norm_mul, mul_comm]
  exact (mul_le_mul hi (scale_bound hx hw) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem pole_shift_bound (hp : p.re = 1) (hX : 1 ≤ X) (hW : 0 ≤ W)
    (hw : Differentiable ℂ w)
    (hw' : ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    let g := poleIntegrand p (scaleWeight X w)
    Integrable (vertical g 2) ∧
      ‖(∫ y, vertical g 2 y) - 2 * Real.pi * scaleWeight X w p‖ ≤
        10 * W * X ^ sigma₀ * Real.pi := by
  have hx : 0 < X := by linarith
  have hd := scaleWeight_differentiable hx hw
  let g := poleIntegrand p (scaleWeight X w)
  have hv (a : ℝ) (ha : a ∈ Icc sigma₀ 2) (ha' : 1 / 10 ≤ |a - 1|) :
      Integrable (vertical g a) ∧ ‖∫ y, vertical g a y‖ ≤ 10 * W * X ^ a * Real.pi := by
    have hgap (z : ℂ) (hz : z.re = a) : 1 / 10 ≤ ‖z - p‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm (z - p))
      rwa [Complex.sub_re, hz, hp]
    refine integrable_vertical ?_ ?_
    · intro z hz
      have hne := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) (hgap z hz))
      exact (hd z).continuousAt.mul
        ((continuousAt_id.sub continuousAt_const).inv₀ hne)
    · intro y
      let z := (a : ℂ) + y * I
      have hr : z.re = a := by simp [z]
      have hi : z.im = y := by simp [z]
      have hb := pole_bound hx (hw' z (hr.symm ▸ ha)) (hgap z hr)
      rw [hr,hi] at hb
      exact hb
  have hab : sigma₀ ≤ 2 := by norm_num [sigma₀]
  obtain ⟨hl,hle⟩ := hv sigma₀ ⟨le_rfl,hab⟩ (by norm_num [sigma₀])
  have hr := (hv 2 ⟨hab,le_rfl⟩ (by norm_num)).1
  have hh (x y : ℝ) (hx' : x ∈ uIcc sigma₀ 2) (hy : |p.im| + 1 < |y|) :
      ‖horizontal g y x‖ ≤ 10 * W * X ^ (2 : ℝ) * (1 + y ^ 2)⁻¹ := by
    rw [uIcc_of_le hab] at hx'
    let z := (x : ℂ) + y * I
    have hre : z.re = x := by simp [z]
    have him : z.im = y := by simp [z]
    have hgap : 1 / 10 ≤ ‖z - p‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (z - p))
      rw [Complex.sub_im, him]
      have ht := abs_add_le (y - p.im) p.im
      rw [sub_add_cancel] at ht
      linarith
    have h := pole_bound hx (hw' z (hre.symm ▸ hx')) hgap
    rw [hre,him] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hx'.2) (by positivity))
      (by positivity))
  have he := shift_pole (p := p) (a := sigma₀) (b := 2)
    (by rw [hp]; norm_num [sigma₀]) (by rw [hp]; norm_num)
    (scaleWeight X w) hd hl hr _ (decay_to_zero (10 * W * X ^ (2 : ℝ))) (by
      filter_upwards [eventually_gt_atTop (|p.im| + 1)] with T hT
      intro x h
      have ht := hT.trans_le (le_abs_self T)
      exact ⟨by simpa using hh x (-T) h (by rwa [abs_neg]),hh x T h ht⟩)
  refine ⟨hr,?_⟩
  rw [he, add_sub_cancel_right]
  exact hle

end SarnakK.Hecke
