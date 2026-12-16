module

public import SarnakK.EdgeMain

/-!
# Decay of a principal term outside the low frequencies
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]


omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem quiet_of_polar {r L t : ℝ} {n : ℕ} {χ : R.Torus →ₜ* Circle}
    {σ : ↥(normOne K) →ₜ* Circle}
    (hc : χ.comp R.project = polarChar σ t) (hs : AngularQuiet σ L n)
    (hr : r ≤ 1/2) (ha : 4*r ≤ 1/(L*(1+(n:ℝ)))) (hd : 2*(dK:ℝ)*r*|t| ≤ 1/4) :
    R.Quiet r χ := by
  rintro _ ⟨x,hx,rfl⟩
  change ‖x.val-1‖ < r at hx
  let y := direction x.val
  have h₀ := hx.le.trans hr
  have hy : ‖y.val.val-1‖ < 4*r := (direction_distance h₀).trans_lt (by linarith)
  let v := Real.log (mixedEmbedding.norm x.val)
  have hv : ‖(Circle.exp (v*t):ℂ)-1‖ ≤ 1/4 := by
    rw [Circle.coe_exp,mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=v*t)).trans ?_
    rw [Real.norm_eq_abs,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hd
    exact (normLog_distance h₀).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) dK])
  have hχ : χ (R.project x) = σ y * Circle.exp (v*t) := DFunLike.congr_fun hc x
  rw [hχ]
  exact (circle_mul_distance _ _).trans ((add_le_add (hs y (hy.trans_le ha)) hv).trans_eq
    (by norm_num))

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
set_option maxHeartbeats 900000 in
theorem far_main {r L t B : ℝ} {n : ℕ} {χ : R.Torus →ₜ* Circle}
    {σ : ↥(normOne K) →ₜ* Circle} (hB : 0 ≤ B) (hL : 0 < L)
    (hc : χ.comp R.project = polarChar σ t) (hs : AngularQuiet σ L n)
    (h₀ : 0 < r) (hr : r ≤ 1/2) (hf : ¬ R.Quiet r χ) :
    B/(1+(n:ℝ))^(dK+5)/(1+t^2)^2 ≤ B * (4*L+8*dK) * r := by
  let T := (1+(n:ℝ))^(dK+5)*(1+t^2)^2
  have hn : 1 ≤ 1+(n:ℝ) := by simp
  have ht : 1 ≤ 1+t^2 := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : 1+(n:ℝ) ≤ T := (le_self_pow₀ hn (by omega : dK+5 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  have h₂ : |t| ≤ T := by
    have h : |t| ≤ 1+t^2 := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
    exact (h.trans (le_self_pow₀ ht (by decide : 2 ≠ 0))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn))
  have h₃ : 1 ≤ (4*L+8*dK)*r*T := by
    by_contra! h
    apply hf
    apply R.quiet_of_polar hc hs hr
    · rw [le_div_iff₀ (by positivity)]
      linarith only [h,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*L*r),
        show 0 ≤ (dK:ℝ)*r*T by unfold T; positivity]
    linarith only [h,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*(dK:ℝ)*r),
      show 0 ≤ L*r*T by unfold T; positivity]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold T at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ hB]

end SarnakK.PrimeTransfer.ArchPeriod
