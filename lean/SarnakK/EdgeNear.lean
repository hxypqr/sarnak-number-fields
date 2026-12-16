module

public import SarnakK.EdgeSpatial
public import SarnakK.EdgeModulus

/-!
# Matching upper and lower bounds for a double tent at small displacement
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem near_density {r M δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8) (hM : 0 < M)
    (h₀ : r ≤ 1) (he : M = ∫ z, R.tent r z ∂μ)
    (hR : 4^2 < Real.exp R.step) (hd : δ ≤ 1/2)
    (hs : 4*δ/M ≤ ((32*r)⁻¹^dK)/2)
    (x y : R.Torus) (h : y⁻¹*x ∈ R.ball δ) :
    ((32*r)⁻¹^dK)/2 ≤
      autocorr μ (blend μ (R.density h₀ M) (R.density h₀ M)) x y := by
  let k := R.density h₀ M
  have hk : Kernel μ k := R.density_probability μ h₀ hM he
  have hf := R.diagonal_floor μ hR hr hr' hk (fun z hz =>
    R.tent_ball (by
      intro hn
      apply hz
      change ((R.tent r z / M:ℝ):ℂ) = 0
      rw [hn,zero_div,Complex.ofReal_zero]))
  have hl (t) : ‖k t - k ((y⁻¹*x)*t)‖ ≤ 4*δ/M := by
    obtain ⟨u,hu,hu'⟩ := h
    change ‖u.val-1‖ < δ at hu
    rw [← hu',norm_sub_rev]
    change ‖((R.tent r (R.project u*t)/M:ℝ):ℂ) - ((R.tent r t/M:ℝ):ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right ((R.tent_shift h₀ u (hu.le.trans hd) t).trans
      (by linarith)) hM.le
  exact le_trans (by linarith only [hs] : ((32*r)⁻¹^dK)/2 ≤ (32*r)⁻¹^dK - 4*δ/M)
    (overlap_floor μ hk.blend_self hf x y (blend_modulus μ hk _ hl))

end SarnakK.PrimeTransfer.ArchPeriod
