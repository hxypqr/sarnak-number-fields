module

public import SarnakK.AnalyticKGamma

/-! # Decompleting functions of finite order on a fixed strip -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField
open scoped Classical

/-- A weak consequence of order at most one. The constant is individual
to each function and may depend on every local parameter. -/
def QuadraticOrder (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1+‖z‖)^2)

theorem QuadraticOrder.mul {f g : ℂ → ℂ} (hf : QuadraticOrder f)
    (hg : QuadraticOrder g) : QuadraticOrder (fun z => f z * g z) := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,k⟩ := hg
  refine ⟨A+B,by positivity,fun z => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h z) (k z) (norm_nonneg _) (by positivity)

theorem QuadraticOrder.translate {f : ℂ → ℂ} (hf : QuadraticOrder f) (a : ℂ) :
    QuadraticOrder (fun z => f (z+a)) := by
  obtain ⟨A,hA,h⟩ := hf
  refine ⟨A * (1+‖a‖)^2,by positivity,fun z => (h _).trans ?_⟩
  rw [Real.exp_le_exp,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_add_le z a,show 0 ≤ ‖a‖*‖z‖ by positivity]) _) hA

theorem QuadraticOrder.strip {f : ℂ → ℂ} (hf : QuadraticOrder f) : QuadraticStrip f := by
  obtain ⟨A,hA,h⟩ := hf
  refine ⟨1,A*5^2,zero_le_one,by positivity, fun z hz => (h _).trans ?_⟩
  rw [one_mul, Real.exp_le_exp,mul_assoc,← mul_pow]
  have hr : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith [hz.1],hz.2.le⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [norm_le_abs_re_add_abs_im z,abs_nonneg z.im]) _) hA

theorem QuadraticOrder.half_power {q : ℝ} (hq : 0 < q) :
    QuadraticOrder (fun z => (q:ℂ)^(z/2)) := by
  refine ⟨|Real.log q|,abs_nonneg _,fun z => ?_⟩
  rw [norm_cpow_eq_rpow_re_of_pos hq,Real.rpow_def_of_pos hq,Real.exp_le_exp,
    Complex.div_ofNat_re]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_re_le_norm z,norm_nonneg z]) (abs_nonneg _)

theorem QuadraticOrder.inv_half_power {q : ℝ} (hq : 0 < q) :
    QuadraticOrder (fun z => ((q:ℂ)^(z/2))⁻¹) := by
  obtain ⟨A,hA,h⟩ := QuadraticOrder.half_power hq
  refine ⟨A,hA,fun z => ?_⟩
  simpa only [neg_div, cpow_neg,norm_neg] using h (-z)

theorem quadratic_gammaR : QuadraticOrder (fun z => (Gammaℝ z)⁻¹) := by
  have h : QuadraticOrder (fun z : ℂ => (Gamma (z/2))⁻¹) := by
    refine ⟨1,zero_le_one,fun z => (reciprocal_gamma_bound _).trans ?_⟩
    rw [one_mul,Real.exp_le_exp,norm_div,norm_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) _
  simpa only [Gammaℝ_def,neg_div,cpow_neg,mul_inv,inv_inv] using
    (QuadraticOrder.half_power Real.pi_pos).mul h

theorem quadratic_gammaC : QuadraticOrder (fun z => (Gammaℂ z)⁻¹) := by
  simpa only [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv] using
    quadratic_gammaR.mul (quadratic_gammaR.translate 1)

variable {K : Type} [Field K] [NumberField K]

theorem InfinityType.quadratic_profile (P : InfinityType K) :
    QuadraticOrder (fun z => (P.profile z)⁻¹) := by
  have h (v : InfinitePlace K) : QuadraticOrder (fun z => (P.factor v z)⁻¹) := by
    unfold InfinityType.factor InfinityType.argument
    by_cases hv : v.IsReal
    · simp only [hv, ite_true, add_assoc]
      exact quadratic_gammaR.translate _
    simp only [hv, ite_false, add_assoc]
    exact quadratic_gammaC.translate _
  have hprod (S : Finset (InfinitePlace K)) :
      QuadraticOrder (fun z => (∏ v ∈ S, P.factor v z)⁻¹) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0,le_rfl,fun z => ?_⟩
      simp
    | @insert a S ha ih =>
      simpa only [Finset.prod_insert ha, mul_inv] using (h a).mul ih
  exact hprod Finset.univ

end SarnakK.Hecke
