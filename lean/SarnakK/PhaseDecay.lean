module

public import SarnakK.PhaseVariation

/-!
# Decay of the normalized tent on the reciprocal length scale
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


def Calm (δ : ℝ) (χ : R.Torus →ₜ* Circle) : Prop :=
  ∀ z ∈ R.ball δ, ‖(χ z:ℂ)-1‖ ≤ 1/4

theorem local_decay (hR : 4^2 < Real.exp R.step)
    {r M δ A : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hr₀ : r ≤ 1)
    (hM : 0 < M) (ha : 0 < A) (hm : r^(dK+1)/A ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (χ : R.Torus →ₜ* Circle) (h : ¬R.Calm δ χ) :
    ‖coeff μ (R.density hr₀ M) χ‖ ≤ (32*8^dK*A)*δ/r := by
  unfold Calm at h
  push Not at h
  obtain ⟨z,⟨u,hu,rfl⟩,hz⟩ := h
  change ‖u.val-1‖ < δ at hu
  have hd := R.supported_difference μ (M:=M) hr₀ χ (R.project u)
    (by positivity : 0 ≤ 4*δ/M) (by
      intro x
      change ‖((R.tent r (R.project u*x)/M:ℝ):ℂ) - ((R.tent r x/M:ℝ):ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hM]
      exact div_le_div_of_nonneg_right ((R.tent_shift hr₀ u (hu.le.trans hδ') x).trans
        (by linarith)) hM.le)
  rw [coeff_difference,norm_mul] at hd
  calc
    _ ≤ 4*(2*μ.real (R.ball r)*(4*δ/M)) := by
      linarith only [hd,mul_le_mul_of_nonneg_right hz.le (norm_nonneg (coeff μ (R.density hr₀ M) χ))]
    _ ≤ 4*(2*(8*r)^dK*(4*δ/(r^(dK+1)/A))) := by
      have hv := R.ball_upper μ hR hr hr'
      gcongr
    _ = _ := by
      rw [pow_succ,mul_pow]
      field_simp
      ring

end SarnakK.PrimeTransfer.ArchPeriod
