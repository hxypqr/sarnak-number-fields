module

public import SarnakK.EdgeSmears

/-!
# Fourier decay from the translated support of the tent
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


theorem supported_difference {r M : ℝ} (hr : r ≤ 1)
    (χ : R.Torus →ₜ* Circle) (z : R.Torus) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x, ‖difference z (R.density hr M) x‖ ≤ L) :
    ‖coeff μ (difference z (R.density hr M)) χ‖ ≤ 2 * μ.real (R.ball r) * L := by
  let U := R.ball r
  let T := (fun x => z*x) ⁻¹' U
  have hu : MeasurableSet U := (R.ball_open _).measurableSet
  have ht : MeasurableSet T := hu.preimage (show Continuous (fun x => z*x) by fun_prop).measurable
  have hv : μ.real T = μ.real U := by
    unfold Measure.real T
    rw [measure_preimage_mul]
  let k := R.density hr M
  have hzero (x) (hx : x ∉ U) : k x = 0 := by
    change ((R.tent r x/M:ℝ):ℂ) = 0
    have hh : R.tent r x = 0 := by
      by_contra he
      exact hx (R.tent_ball he)
    rw [hh,zero_div,Complex.ofReal_zero]
  have hb : ∀ᵐ x ∂μ, ‖conj (χ x:ℂ) * difference z k x‖ ≤
      (U ∪ T).indicator (fun _ : R.Torus => L) x := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul,Complex.norm_conj,Circle.norm_coe,one_mul]
    by_cases hx : x ∈ U ∪ T
    · rw [Set.indicator_of_mem hx]
      exact hl x
    rw [Set.indicator_of_notMem hx,difference_apply,
      hzero x (fun h => hx (Or.inl h)),hzero (z*x) (fun h => hx (Or.inr h)),sub_zero,norm_zero]
  have hi := (integrable_const (μ:=μ) L).indicator (hu.union ht)
  refine (norm_integral_le_of_norm_le hi hb).trans ?_
  rw [integral_indicator_const _ (hu.union ht),smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hL
  rw [two_mul]
  change μ.real (U ∪ T) ≤ μ.real U + μ.real U
  exact (measureReal_union_le _ _).trans (by rw [hv])

end SarnakK.PrimeTransfer.ArchPeriod
