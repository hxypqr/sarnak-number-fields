module

public import SarnakK.EdgeNear

/-!
# One family of small kernels that minorizes all near-prime edges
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

set_option maxHeartbeats 1300000 in
theorem edge_smears (hR : 4^2 < Real.exp R.step) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/8 → ∃ s : R.Smear μ r A,
      ∀ x y : R.Torus, y⁻¹*x ∈ R.ball (c*r) →
      ((32*r)⁻¹^dK)/2 ≤ autocorr μ (blend μ s.k s.k) x y := by
  obtain ⟨A,hA,h⟩ := R.smears_with_density μ
  let c := min 1 (1/(8*A*32^dK))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  refine ⟨A,c,hA,hc,hc',fun r hr hr' => ?_⟩
  have hr₀ : r ≤ 1 := by linarith
  obtain ⟨s,M,hM,hm,he,hk⟩ := h r hr hr₀
  refine ⟨s,fun x y hxy => ?_⟩
  have hd := (mul_le_of_le_one_left hr.le hc').trans (by linarith : r ≤ 1/2)
  rw [hk]
  refine R.near_density μ hr hr' hM hr₀ he hR hd ?_ x y hxy
  calc
    _ ≤ (4*(1/(8*A*32^dK)*r))/(r^(dK+1)/A) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(8*A*32^dK))) hr.le)
        (by norm_num : (0:ℝ) ≤ 4)) hM.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm
    _ = _ := by
      rw [pow_succ,inv_pow,mul_pow]
      field_simp
      ring

end SarnakK.PrimeTransfer.ArchPeriod
