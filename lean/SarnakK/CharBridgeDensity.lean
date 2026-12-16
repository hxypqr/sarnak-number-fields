module

public import SarnakK.CharBridgeVolume
public import SarnakK.CharBridgeKernel
public import SarnakK.CompactDifference

/-! # Normalizing the local probability density and its frequency tail -/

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

omit [μ.IsHaarMeasure] in
theorem tent_lower {r : ℝ} (hr : r ≤ 1) :
    μ.real (R.ball (r/2)) * (r/2) ≤ ∫ z, R.tent r z ∂μ := by
  have hi : Integrable (R.tent r) μ :=
    (R.tent_continuous hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (setIntegral_le_integral (s:=R.ball (r/2)) hi
    (Filter.Eventually.of_forall (R.tent_nonneg r)))
  exact setIntegral_ge_of_const_le (R.ball_open _).measurableSet (measure_ne_top _ _)
    (fun _ hz => R.tent_half hz) hi.integrableOn

def density {r : ℝ} (hr : r ≤ 1) (M : ℝ) : C(R.Torus,ℂ) :=
  ⟨fun z => (↑(R.tent r z / M) : ℂ),
    Complex.continuous_ofReal.comp ((R.tent_continuous hr).div_const _)⟩

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem density_norm {r M : ℝ} (hr : r ≤ 1) (hM : 0 < M) (z : R.Torus) :
    ‖R.density hr M z‖ = R.tent r z / M := by
  change ‖((R.tent r z / M : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (R.tent_nonneg r _) hM.le)]

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem density_probability {r M : ℝ} (hr : r ≤ 1) (hM : 0 < M)
    (he : M = ∫ z, R.tent r z ∂μ) : Kernel μ (R.density hr M) := by
  refine ⟨?_,fun z => ?_⟩
  · change (∫ z, ((R.tent r z/M:ℝ):ℂ) ∂μ) = 1
    rw [integral_complex_ofReal,integral_div,← he,div_self hM.ne',Complex.ofReal_one]
  · rw [R.density_norm hr hM]
    rfl

omit [μ.IsHaarMeasure] in
theorem density_energy {r M : ℝ} (h₀ : 0 ≤ r) (hr : r ≤ 1) (hM : 0 < M)
    (h : Kernel μ (R.density hr M)) :
    (∫ z, ‖R.density hr M z‖^2 ∂μ) ≤ r / M := by
  let k := R.density hr M
  have hi : Integrable (fun z => (r/M)*‖k z‖) μ :=
    (continuous_const.mul k.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    (Filter.Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ((R.density_norm hr hM z).trans_le
      (div_le_div_of_nonneg_right (R.tent_le h₀ _) hM.le)) (norm_nonneg _)
  · rw [integral_const_mul,h.mass,mul_one]

theorem density_tail {r M δ : ℝ} (hr : r ≤ 1) (hM : 0 < M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (χ : R.Torus →ₜ* Circle)
    (h : ∃ z ∈ R.ball δ, 1/2 < ‖(χ z : ℂ)-1‖) :
    ‖coeff μ (R.density hr M) χ‖ ≤ 8*δ/M := by
  obtain ⟨z,⟨u,hu,rfl⟩,hz⟩ := h
  change ‖u.val-1‖ < δ at hu
  have hh := coeff_le_difference μ _ (R.density hr M) χ 1 hz
  rw [pow_one,Function.iterate_one] at hh
  refine hh.trans ?_
  have hi : ‖difference (R.project u) (R.density hr M)‖ ≤ 4*δ/M := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change ‖((R.tent r (R.project u*x)/M:ℝ):ℂ) - ((R.tent r x/M:ℝ):ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right ((R.tent_shift hr u (hu.le.trans hδ') x).trans
      (by linarith)) hM.le
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end ArchPeriod
end SarnakK.PrimeTransfer
