module

public import SarnakK.AnalyticKLog

/-! # Explicit logarithmic Gaussian kernels at all archimedean places -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set MeasureTheory
open scoped Classical Convolution

def rayHeat (x : ℝ) : ℂ := Real.exp (-x)

theorem rayHeat_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin rayHeat s (Gamma s) := by
  constructor
  · simpa only [MellinConvergent,smul_eq_mul,rayHeat,mul_comm] using GammaIntegral_convergent hs
  rw [Gamma_eq_integral hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  exact mul_comm _ _

def realHeat (x : ℝ) : ℂ := (2:ℂ) • rayHeat (Real.pi * x ^ (2:ℝ))

theorem realHeat_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin realHeat s (Gammaℝ s) := by
  have h := rayHeat_mellin (s:=s/2) (by rw [div_ofNat_re]; positivity)
  let g := fun x => rayHeat (Real.pi * x)
  have hg : MellinConvergent g (s/2) := (MellinConvergent.comp_mul_left Real.pi_pos).mpr h.1
  have h₀ : MellinConvergent (fun x => g (x^(2:ℝ))) s :=
    (MellinConvergent.comp_rpow (by norm_num : (2:ℝ) ≠ 0)).mpr (by simpa using hg)
  refine ⟨h₀.const_smul (2:ℂ),?_⟩
  change mellin (fun x => (2:ℂ) • g (x^(2:ℝ))) s = _
  rw [mellin_const_smul,mellin_comp_rpow,abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← Complex.coe_smul,smul_eq_mul,smul_eq_mul,ofReal_inv,ofReal_ofNat]
  unfold g
  rw [mellin_comp_mul_left _ _ Real.pi_pos,h.2,smul_eq_mul,Gammaℝ_def,neg_div]
  ring

def logGaussian (y : ℝ) : ℂ := realHeat (Real.exp y)

theorem logGaussian_moment {s : ℂ} (hs : 0 < s.re) :
    LogMoment logGaussian s (Gammaℝ s) := by
  have h := realHeat_mellin hs
  refine ⟨(mellin_convergent_log realHeat s).mp h.1,?_,?_,(mellin_log realHeat s).symm.trans h.2⟩
  · refine ⟨2 * Real.exp (s.re^2),by positivity,fun y => ?_⟩
    simp only [mellinTilt, logGaussian, realHeat, rayHeat, norm_mul, Complex.norm_exp,
      mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,norm_smul,Complex.norm_ofNat,norm_real,
      Real.norm_eq_abs,Real.abs_exp,Real.rpow_two]
    rw [mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hp : 0 ≤ Real.pi * (Real.exp y)^2 := by positivity
    rcases le_total y 0 with hy|hy
    · linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hy,sq_nonneg s.re]
    have he : y^2 ≤ (Real.exp y)^2 :=
      pow_le_pow_left₀ hy (by linarith [Real.add_one_le_exp y]) _
    have he' := le_mul_of_one_le_left (sq_nonneg (Real.exp y))
      (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
    nlinarith [sq_nonneg (s.re-y)]
  unfold mellinTilt logGaussian realHeat rayHeat
  simp only [Real.rpow_two]
  fun_prop

theorem LogMoment.tilt {f : ℝ → ℂ} {s a z : ℂ} (h : LogMoment f (s+a) z) :
    LogMoment (mellinTilt a f) s z := by
  constructor <;> rw [mellinTilt_weight]
  · exact h.integrable
  · exact h.bounded
  · exact h.continuous
  exact h.value

variable {K : Type} [Field K] [NumberField K]

def InfinityType.heatAt (P : InfinityType K) (v : InfinitePlace K) : ℝ → ℂ :=
  let a := (P.τ v:ℂ)*I + P.offset v
  if v.IsReal then mellinTilt a logGaussian
  else (mellinTilt a logGaussian ⋆[ContinuousLinearMap.mul ℂ ℂ] mellinTilt (a+1) logGaussian)

theorem InfinityType.heatAt_moment (P : InfinityType K) (v : InfinitePlace K)
    {s : ℂ} (hs : 0 < s.re) : LogMoment (P.heatAt v) s (P.factor v s) := by
  let a := (P.τ v:ℂ)*I + P.offset v
  have h₀ : 0 ≤ P.offset v := by unfold InfinityType.offset; split <;> positivity
  have h₁ : 0 < (s+a).re := by simp [a]; linarith
  have h₂ : 0 < (s+(a+1)).re := by rw [← add_assoc,add_re,one_re]; linarith
  have h := (logGaussian_moment h₁).tilt
  have h' := (logGaussian_moment h₂).tilt
  have he : P.argument v s = s + a := by unfold InfinityType.argument a; ring
  rw [InfinityType.factor,he]
  unfold InfinityType.heatAt
  by_cases hv : v.IsReal
  · simp only [hv,ite_true]
    exact h
  simp only [hv,ite_false]
  rw [← Gammaℝ_mul_Gammaℝ_add_one,add_assoc s a 1]
  exact h.convolution h'

end SarnakK.Hecke
