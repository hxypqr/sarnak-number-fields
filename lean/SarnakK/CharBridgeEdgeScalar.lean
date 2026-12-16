module

public import SarnakK.CharBridgePrice

/-! # The explicit contour and missing-prime costs on a logarithmic window -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem log_window_cost {a U B T C C₀ R L κ F X E Z : ℝ}
    (ha : 0 ≤ a) (hU : 0 ≤ U) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hR : 0 < R) (hL : 0 ≤ L)
    (hF : 1 ≤ F) (hX : 1 ≤ X) (hZ : 0 ≤ Z)
    (hlog : Real.log (B*T) ≤ κ*F) (hE : E ≤ Z * F) :
    modeBudget a U (3/4) B T C X R L C₀ + E ≤
      (highPrice a U C C₀ R L 0 κ + Z) * F^2 * X^sigma₀ := by
  have hX' := zero_lt_one.trans_le hX
  have hF' := zero_lt_one.trans_le hF
  have hlog' : 1 + Real.log (B*T)^2 ≤ (1+κ^2)*F^2 := by
    have he := pow_le_pow_left₀ (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB hT)) hlog 2
    rw [mul_pow] at he
    linarith [one_le_pow₀ (n:=2) hF]
  have hθ : X^(3/4:ℝ) ≤ F^2*X^sigma₀ := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF))
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num [sigma₀])
  have hz : E ≤ Z * F^2 * X^sigma₀ :=
    hE.trans ((mul_le_mul_of_nonneg_left (le_self_pow₀ hF (by norm_num : 2 ≠ 0)) hZ).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX (by norm_num [sigma₀]))))
  rw [add_mul,add_mul]
  refine add_le_add ?_ hz
  unfold modeBudget highPrice
  rw [Real.mul_rpow hR.le hX'.le]
  calc
    _ ≤ 2*C₀*(L*((180000*(C+U+1)*7+10)*((1+κ^2)*F^2))*X^sigma₀/2 +
      a*(L*(R^(3/4:ℝ)*(F^2*X^sigma₀)))) := by gcongr
    _ = _ := by ring

theorem price_absorb {Q F Y D : ℝ} (hQ : 1 ≤ Q) (hF : 1 ≤ F)
    (hY : Q ≤ Y) (hD : D ≤ Q^((1:ℝ)/400)) (h₂ : F^32 ≤ Q) :
    D * F^2 * Y^sigma₀ / Y ≤ Q^(-(1:ℝ)/20) := by
  have hF' := zero_lt_one.trans_le hF
  have hQ' := zero_lt_one.trans_le hQ
  have hY' := hQ'.trans_le hY
  have h₁ : F^2 ≤ Q^((1:ℝ)/16) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/16))
    rw [← Real.rpow_natCast_mul hF'.le,← Real.rpow_natCast]
    exact le_of_eq (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hQ' hY (by norm_num : -(1:ℝ)/20 ≤ 0))
  calc
    _ ≤ Y^((1:ℝ)/400) * Y^((1:ℝ)/16) * Y^sigma₀ / Y := by
      apply div_le_div_of_nonneg_right _ hY'.le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hD.trans (Real.rpow_le_rpow hQ'.le hY (by norm_num)))
        (h₁.trans (Real.rpow_le_rpow hQ'.le hY (by norm_num))) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hY',← Real.rpow_add hY',← Real.rpow_sub_one hY'.ne']
      norm_num [sigma₀]

end SarnakK.Hecke