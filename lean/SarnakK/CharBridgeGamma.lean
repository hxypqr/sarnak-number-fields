module

public import SarnakK.CharBridgeConvexity

/-! # Gamma ratios on two lines four units apart -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Complex

/-- In the recurrence the reciprocal Gamma function is entire, taking
zero at the poles. This includes exact trivial-zero ordinates. -/
theorem gammaR_four (s : ℂ) : ‖Gammaℝ (s+4) / Gammaℝ s‖ ≤ (‖s‖+2)^2 := by
  by_cases hz : Gammaℝ s = 0
  · rw [hz, div_zero, norm_zero]
    positivity
  have h₀ : s ≠ 0 := by
    intro h
    exact hz (Gammaℝ_eq_zero_iff.mpr ⟨0, by simp [h]⟩)
  have h₂ : s + 2 ≠ 0 := by
    intro h
    exact hz (Gammaℝ_eq_zero_iff.mpr ⟨1, by simpa using eq_neg_of_add_eq_zero_left h⟩)
  have h : Gammaℝ (s+4) / Gammaℝ s = s * (s+2) / 2 / Real.pi / 2 / Real.pi := by
    rw [show s+4 = s+2+2 by ring, Gammaℝ_add_two h₂, Gammaℝ_add_two h₀]
    field_simp
  rw [h, norm_div, norm_div, norm_div, norm_div, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  refine (div_le_self (by positivity) hπ).trans ?_
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  refine (div_le_self (by positivity) hπ).trans ?_
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  rw [sq]
  exact mul_le_mul (by linarith) (by simpa using norm_add_le s 2)
    (norm_nonneg _) (by positivity)

theorem gammaC_four (s : ℂ) : ‖Gammaℂ (s+4) / Gammaℂ s‖ ≤ (‖s‖+3)^4 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one,
    show s+4+1 = s+1+4 by ring, mul_div_mul_comm, norm_mul, show (4:ℕ) = 2+2 by decide,
    pow_add]
  refine mul_le_mul ((gammaR_four s).trans ?_) ((gammaR_four (s+1)).trans ?_)
    (norm_nonneg _) (by positivity)
  · gcongr; linarith
  · have hn : ‖s+1‖ ≤ ‖s‖+1 := by simpa using norm_add_le s 1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end SarnakK.Hecke