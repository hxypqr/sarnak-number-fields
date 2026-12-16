module

public import SarnakK.CharBridgeUnique
public import SarnakK.CharBridgeShifted

/-!
# Moving the radial frequency to a unit interval before counting angular modes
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
theorem slab_near {χ : R.Torus →ₜ* Circle} {σ : ↥(normOne K) →ₜ* Circle}
    {t u r L : ℝ} {n : ℕ} (ht : |t-u| ≤ 1)
    (hc : χ.comp R.project = polarChar σ t) (hs : AngularQuiet σ L n)
    (hr : r ≤ 1/4) (ha : 12*r ≤ 1/(L*(1+(n:ℝ)))) (hd : 2*(dK:ℝ)*r ≤ 1/12) :
    NearChar (R.shift (polarChar 1 u) χ) r (1/4) := by
  intro x hx
  let y := direction x.val
  have h₀ := hx.le.trans (by linarith : r ≤ 1/2)
  have hy : ‖y.val.val-1‖ < 4*r :=
    (direction_distance h₀).trans_lt (by linarith)
  have hr₀ := (norm_nonneg _).trans_lt hx
  have hσ : ‖(σ y:ℂ)-1‖ ≤ 1/6 := by
    have h := hs y (by linarith)
    have h' := hs (y^2) ((square_unit_control y (by linarith)).trans_lt (by linarith))
    rw [map_pow] at h'
    linarith [square_circle_control (σ y) (by linarith)]
  let v := Real.log (mixedEmbedding.norm x.val)
  have hv : ‖(Circle.exp (v*(t-u)):ℂ)-1‖ ≤ 1/12 := by
    rw [Circle.coe_exp,mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=v*(t-u))).trans ?_
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg v) ht).trans ?_
    exact (normLog_distance h₀).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) dK])
  have hχ : χ (R.project x) = σ y * Circle.exp (v*t) := DFunLike.congr_fun hc x
  have h₁ : polarChar (K:=K) 1 u x = Circle.exp (v*u) := one_mul _
  change ‖((polarChar (K:=K) 1 u x / χ (R.project x) : Circle):ℂ)-1‖ ≤ _
  rw [circle_distance,norm_sub_rev,← circle_distance,hχ,h₁,mul_div_assoc,
    ← Circle.exp_sub,← mul_sub]
  exact (circle_mul_distance _ _).trans ((add_le_add hσ hv).trans_eq (by norm_num))

end SarnakK.PrimeTransfer.ArchPeriod
