module

public import SarnakK.CharBridgeDensity

/-! # Probability kernels at arbitrary scales with field-dimensional energy -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory CompactFourier

namespace ArchPeriod
variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

def Quiet (δ : ℝ) (χ : R.Torus →ₜ* Circle) : Prop :=
  ∀ z ∈ R.ball δ, ‖(χ z:ℂ)-1‖ ≤ 1/2

structure Smear (r A : ℝ) where
  k : C(R.Torus,ℂ)
  one : Kernel μ k
  small : ∀ z, k z ≠ 0 → z ∈ R.ball r
  energy : (∫ z, ‖k z‖^2 ∂μ) ≤ A*(r⁻¹)^dK
  tail : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ χ : R.Torus →ₜ* Circle,
    ¬ R.Quiet δ χ → ‖coeff μ k χ‖ ≤ 8*δ*A*(r⁻¹)^(dK+1)

set_option maxHeartbeats 1600000 in
theorem smears_with_density : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ hr : r ≤ 1,
    ∃ s : R.Smear μ r A, ∃ M : ℝ, 0 < M ∧ r^(dK+1)/A ≤ M ∧
      M = (∫ z, R.tent r z ∂μ) ∧ s.k = R.density hr M := by
  obtain ⟨c,hc,hvol⟩ := R.ball_volume μ
  let A := 2^(dK+1)/c
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,fun r hr hr' => ?_⟩
  let M := ∫ z, R.tent r z ∂μ
  have hm : r^(dK+1)/A ≤ M := by
    calc
      _ = c*(r/2)^dK*(r/2) := by
        unfold A
        rw [pow_succ,pow_succ,div_pow]
        field_simp
      _ ≤ μ.real (R.ball (r/2))*(r/2) :=
        mul_le_mul_of_nonneg_right (hvol _ (by positivity) (by linarith)) (by positivity)
      _ ≤ M := R.tent_lower μ hr'
  have hM := (by positivity : 0 < r^(dK+1)/A).trans_le hm
  have hi : M⁻¹ ≤ A*(r⁻¹)^(dK+1) := by
    rw [inv_pow,← div_eq_mul_inv,← inv_div]
    exact (inv_le_inv₀ hM (by positivity)).mpr hm
  have hk := R.density_probability μ hr' hM rfl
  refine ⟨⟨R.density hr' M,hk,?_,?_,?_⟩,M,hM,hm,rfl,rfl⟩
  · intro z hz
    exact R.tent_ball (by
      intro hn
      apply hz
      change ((R.tent r z / M:ℝ):ℂ) = 0
      rw [hn,zero_div,Complex.ofReal_zero])
  · refine (R.density_energy μ hr.le hr' hM hk).trans ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hi hr.le).trans_eq ?_
    rw [pow_succ]
    field_simp
  · intro δ hd hd' χ h
    unfold Quiet at h
    push Not at h
    refine (R.density_tail μ hr' hM hd hd' χ h).trans ?_
    rw [div_eq_mul_inv,mul_assoc (8*δ)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem smears : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    Nonempty (R.Smear μ r A) := by
  obtain ⟨A,hA,h⟩ := R.smears_with_density μ
  exact ⟨A,hA,fun r hr hr' => ⟨(h r hr hr').choose⟩⟩

end ArchPeriod
end SarnakK.PrimeTransfer
