module

public import SarnakK.AnalyticKUnfold
public import SarnakK.AnalyticKTheta

/-! # Rapid decay and the two absolutely convergent Mellin integrals -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set MeasureTheory Filter Asymptotics
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A constant term plus an ideal theta sum in the norm variable.
The pure imaginary shift recentres the poles of a norm twist. -/
def idealTheta (χ : HeckeCharacter K) (P : InfinityType K) (q : ℝ) (a c : ℂ) (x : ℝ) : ℂ :=
  c + mellinTilt a (idealHeat χ P q) (Real.log x)

theorem idealTheta_integrable (χ : HeckeCharacter K) (P : InfinityType K)
    {q : ℝ} (hq : 0 < q) (a c : ℂ) :
    LocallyIntegrableOn (idealTheta χ P q a c) (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  have h : Continuous (mellinTilt a (idealHeat χ P q)) :=
    (show Continuous (fun x : ℝ => exp (a*x)) by fun_prop).mul (idealHeat_continuous χ P hq)
  exact continuousOn_const.add (h.comp_continuousOn (Real.continuousOn_log.mono
    (fun _ hx => ne_of_gt hx)))

theorem idealTheta_decay (χ : HeckeCharacter K) (P : InfinityType K)
    {q : ℝ} (hq : 0 < q) {a : ℂ} (ha : a.re = 0) (c : ℂ) (r : ℝ) :
    (fun x => idealTheta χ P q a c x - c) =O[atTop] (fun x => x ^ r) := by
  let b := max 2 (-r)
  have hb : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C,hC,h⟩ := (idealHeat_uniform χ P hq (s:=(b:ℂ)) hb).2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp := zero_lt_one.trans_le hx
  have ht := h (Real.log x)
  simp only [mellinTilt,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at ht
  simp only [idealTheta,add_sub_cancel_left,mellinTilt,norm_mul,norm_exp,mul_re,ha,
    ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  have h₀ : -b ≤ r := neg_le.mp (le_max_right 2 (-r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h₀) hC)
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _),
    Real.rpow_def_of_pos hp,mul_comm (Real.log x),mul_comm]
  exact ht

theorem idealTheta_mellin (χ : HeckeCharacter K) (P : InfinityType K)
    {q : ℝ} (hq : 0 < q) (a c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun x => idealTheta χ P q a c x - c) (s-a) =
      (q:ℂ)^(s/2) * P.profile s * (∑' J, idealTerm χ s J) := by
  rw [mellin_log]
  simp only [idealTheta,Real.log_exp,add_sub_cancel_left]
  rw [mellinTilt_weight,sub_add_cancel]
  exact idealHeat_integral χ P hq hs

/-- A transformation only on the positive real axis. All analytic and
growth data of the WeakFEPair are constructed from the kernels. -/
def ThetaTransform (χ : HeckeCharacter K) (P : InfinityType K)
    (q : ℝ) (ρ : Option ℝ) (c d ε : ℂ) : Prop :=
  ∀ x : ℝ, 0 < x →
    idealTheta χ P q (twistShift ρ) c (1/x) =
      (ε * x) * idealTheta χ⁻¹ P.dual q (-twistShift ρ) d x

def thetaPair {χ : HeckeCharacter K} {P : InfinityType K} {q : ℝ}
    {ρ : Option ℝ} {c d ε : ℂ} (hq : 0 < q) (hε : ‖ε‖ = 1)
    (h : ThetaTransform χ P q ρ c d ε) : WeakFEPair ℂ where
  f := idealTheta χ P q (twistShift ρ) c
  g := idealTheta χ⁻¹ P.dual q (-twistShift ρ) d
  k := 1
  ε := ε
  f₀ := c
  g₀ := d
  hf_int := idealTheta_integrable χ P hq _ _
  hg_int := idealTheta_integrable χ⁻¹ P.dual hq _ _
  hk := zero_lt_one
  hε := norm_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero)
  h_feq := fun x hx => by rw [Real.rpow_one,smul_eq_mul]; exact h x hx
  hf_top := idealTheta_decay χ P hq (twistShift_re ρ) _
  hg_top := idealTheta_decay χ⁻¹ P.dual hq (by rw [neg_re,twistShift_re,neg_zero]) _

end SarnakK.Hecke
