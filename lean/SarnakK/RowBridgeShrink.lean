module

public import SarnakK.RowBridgeShape

/-!
# One small loss pays for both rounding and the translation of the divided box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

variable {C θ : ℝ} {L : ℕ}

def shrinkSides (L : ℕ) (θ : ℝ) : ℕ := ⌊(L : ℝ) / θ^2⌋₊

set_option maxHeartbeats 800000 in
theorem shrinkSides.bounds (hc : 0 ≤ C) (hθ : 1 < θ) (hu : θ ≤ 2)
    (hL : 8 * (C + 3) ≤ (L : ℝ) * (θ - 1)) :
    shrinkSides L θ ≤ L ∧
      (L : ℝ) / θ^3 ≤ shrinkSides L θ ∧
      θ * ((shrinkSides L θ : ℝ)+1) + C ≤ (L : ℝ)-1 := by
  have ht : 0 < θ := zero_lt_one.trans hθ
  have h₁ : (shrinkSides L θ : ℝ) ≤ (L : ℝ)/θ^2 :=
    Nat.floor_le (by positivity)
  have h₂ : (L : ℝ)/θ^2 < (shrinkSides L θ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.cast_le.mp (h₁.trans (div_le_self (by positivity) (one_le_pow₀ hθ.le))),?_,?_⟩
  · have h : (L : ℝ)/θ^3 + 1 ≤ (L : ℝ)/θ^2 := by
      rw [← le_sub_iff_add_le',show (L : ℝ)/θ^2 - L/θ^3 = L*(θ-1)/θ^3 by field_simp,
        le_div_iff₀ (by positivity),one_mul]
      linarith only [hL,hc,pow_le_pow_left₀ ht.le hu 3]
    linarith only [h,h₂]
  · have h : θ * (θ + C + 1) ≤ 8*(C+3) := by
      have h₀ : θ + C + 1 ≤ C+3 := by linarith
      exact mul_le_mul (by linarith : θ ≤ 8) h₀ (by positivity) (by norm_num)
    have h₃ := (le_div_iff₀ (by positivity : 0 < θ^2)).mp h₁
    apply le_of_mul_le_mul_left _ ht
    linarith only [h.trans hL,h₃]

end SarnakK.OrdinaryLaw
