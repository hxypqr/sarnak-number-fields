module

public import SarnakK.AnalyticKClassical

/-! # Quadratic exponential growth of the archimedean factors on the right -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory
open scoped Classical

/-- On the right we stay in the region of absolute convergence. -/
def RightQuadratic (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 2 ≤ z.re → ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖)^2)

theorem RightQuadratic.of_bound {f : ℂ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ z : ℂ, 2 ≤ z.re → ‖f z‖ ≤ A * Real.exp (B * (1 + ‖z‖)^2)) :
    RightQuadratic f := by
  refine ⟨A+B,by positivity,fun z hz => (h z hz).trans ?_⟩
  rw [add_mul,Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (le_mul_of_one_le_right hA (one_le_pow₀ (by simp : 1 ≤ 1 + ‖z‖) (n:=2))).trans
    (by linarith [Real.add_one_le_exp (A * (1 + ‖z‖)^2)])

theorem RightQuadratic.bounded {f : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z : ℂ, 2 ≤ z.re → ‖f z‖ ≤ A) : RightQuadratic f :=
  .of_bound hA (le_rfl : (0:ℝ) ≤ 0) (by simpa)

theorem RightQuadratic.mul {f g : ℂ → ℂ} (hf : RightQuadratic f) (hg : RightQuadratic g) :
    RightQuadratic (fun z => f z * g z) := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,k⟩ := hg
  refine ⟨A+B,by positivity,fun z hz => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (h z hz) (k z hz) (norm_nonneg _) (by positivity)

theorem RightQuadratic.pow {f : ℂ → ℂ} (hf : RightQuadratic f) (n : ℕ) :
    RightQuadratic (fun z => f z ^ n) := by
  induction n with
  | zero => exact .bounded zero_le_one (by simp)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem RightQuadratic.shift {f : ℂ → ℂ} (hf : RightQuadratic f) :
    RightQuadratic (fun z => f (z+1)) := by
  obtain ⟨A,hA,h⟩ := hf
  refine ⟨A*2^2,by positivity,fun z hz => (h _ (by rw [add_re,one_re]; linarith)).trans ?_⟩
  rw [Real.exp_le_exp,mul_assoc,← mul_pow]
  have he := norm_add_le z 1
  rw [norm_one] at he
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [norm_nonneg z]) _) hA

private theorem gaussian_upper (s : ℂ) (hs : 2 ≤ s.re) (x : ℝ) :
    ‖mellinTilt s logGaussian x‖ ≤
      Real.exp ((1+‖s‖)^2) * ‖mellinTilt 1 logGaussian (x + -1)‖ := by
  have h (z : ℂ) (y : ℝ) : ‖mellinTilt z logGaussian y‖ =
      2 * Real.exp (z.re*y - Real.pi*(Real.exp y)^2) := by
    simp only [mellinTilt,logGaussian,realHeat,rayHeat,norm_mul,Complex.norm_exp,
      mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,norm_smul,Complex.norm_ofNat,norm_real,
      Real.norm_eq_abs,Real.abs_exp,Real.rpow_two]
    rw [mul_left_comm,← Real.exp_add,sub_eq_add_neg]
  rw [h,h,mul_left_comm (Real.exp _),← Real.exp_add,one_re,one_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have he : 2 * Real.exp (x + -1) ≤ Real.exp x := by
    simpa only [← Real.exp_add,show 1 + (x + -1) = x by ring] using
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)
        (Real.exp_pos (x + -1)).le
  have ht : (Real.exp x)^2 ≤ Real.pi * (Real.exp x)^2 - Real.pi * (Real.exp (x + -1))^2 := by
    have hu := pow_le_pow_left₀ (by positivity) he 2
    have hv : 0 ≤ (Real.exp x)^2 - (Real.exp (x + -1))^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hv]
  rcases le_total x 0 with hx|hx
  · nlinarith [norm_nonneg s,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s.re-1 by linarith) hx,
      sq_nonneg (Real.exp x)]
  have hu : x^2 ≤ (Real.exp x)^2 := pow_le_pow_left₀ hx
    (by linarith [Real.add_one_le_exp x]) _
  nlinarith [sq_nonneg (‖s‖-x),mul_le_mul_of_nonneg_right (re_le_norm s) hx,norm_nonneg s]

theorem rightQuadratic_gammaR : RightQuadratic Gammaℝ := by
  let b (x : ℝ) := ‖mellinTilt 1 logGaussian (x + -1)‖
  have hb : Integrable b :=
    (logGaussian_moment (s:=1) (by norm_num)).integrable.norm.comp_add_right (-1)
  refine .of_bound (integral_nonneg (μ:=volume) (f:=b) (fun x => norm_nonneg _)) zero_le_one ?_
  intro z hz
  rw [← (logGaussian_moment (s:=z) (by linarith)).value,one_mul,mul_comm,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hb.const_mul _) (Filter.Eventually.of_forall
    (gaussian_upper z hz))

theorem rightQuadratic_gammaC : RightQuadratic Gammaℂ := by
  simpa only [Gammaℝ_mul_Gammaℝ_add_one] using rightQuadratic_gammaR.mul rightQuadratic_gammaR.shift

end SarnakK.Hecke
