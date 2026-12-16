module

public import SarnakK.RowBridgeInverse

/-!
# A mesh of diameter one over L produces a multiplier distortion of order one over L
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)
open Frequency

set_option maxHeartbeats 1500000 in
theorem close_multiplier (e : Coordinates K) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {a b : 𝓞 K} {n : ℕ} {L : ℝ}, 0 < n → 0 < L → a ≠ 0 →
      (n:ℝ)⁻¹ • arch K a ∈ dyadicWindow K →
      dist ((n:ℝ)⁻¹ • arch K a) ((n:ℝ)⁻¹ • arch K b) ≤ 1/L →
      MultiplierControl e a b (1 + C/L) := by
  obtain ⟨T,hT⟩ := timeMul_extension e
  refine ⟨2 + 2*‖T‖^2,le_add_of_nonneg_right (by positivity),?_⟩
  intro a b n L hn hl ha hw hd x
  have hn' : 0 < (n : ℝ) := by positivity
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn').le,
    inv_mul_le_iff₀ hn'] at hd
  have hu := dyadic_inverse_bound T hT hn ha hw x
  have hop : ‖timeMul e a - timeMul e b‖ ≤ ‖T‖ * ((n:ℝ) * (1/L)) := by
    rw [← hT a,← hT b,← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hh : ‖timeMul e a x - timeMul e b x‖ ≤ (2 + 2*‖T‖^2)/L * ‖timeMul e a x‖ := by
    refine ((timeMul e a - timeMul e b).le_opNorm x).trans ?_
    calc
      _ ≤ ‖T‖ * ((n:ℝ) * (1/L)) * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = (‖T‖/L) * ((n:ℝ)*‖x‖) := by ring
      _ ≤ (‖T‖/L) * (2*‖T‖ * ‖timeMul e a x‖) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (2*‖T‖^2)/L * ‖timeMul e a x‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by norm_num)
  have he := norm_sub_norm_le (timeMul e b x) (timeMul e a x)
  rw [norm_sub_rev] at he
  linarith only [he,hh]

end SarnakK.OrdinaryLaw
