module

public import SarnakK.CharBridgeHighAngular

/-! # Paying the contour shift and polar losses with a power of the prime scale -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem contour_room {F P X : ℝ} (hF : 1 ≤ F) (hP : 0 < P) (hp : P^2 ≤ F)
    (hX : F^32 ≤ X) :
    F^2 * X^sigma₀ ≤ X / P^2 ∧ X^(3/4:ℝ) ≤ X / P^2 := by
  have hF' := zero_lt_one.trans_le hF
  have hX1 := (one_le_pow₀ hF).trans hX
  have hX' := zero_lt_one.trans_le hX1
  have h3 : F^3 ≤ X^(1-sigma₀) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity : 0 ≤ F^32) hX
      (by norm_num [sigma₀] : 0 ≤ 1-sigma₀))
    rw [← Real.rpow_natCast_mul hF'.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hF (by norm_num [sigma₀])
  have h : F^2 * X^sigma₀ ≤ X / P^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ F^2 * X^sigma₀ * F := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = F^3 * X^sigma₀ := by ring
      _ ≤ X^(1-sigma₀) * X^sigma₀ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = X := by rw [← Real.rpow_add hX',sub_add_cancel,Real.rpow_one]
  refine ⟨h,le_trans ?_ h⟩
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF))
  exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [sigma₀])

def highPrice (a U C C₀ R L Z κ : ℝ) :=
  2*C₀ * (L * ((180000*(C+U+1)*7+10)*(1+κ^2))/2 +
    a * (L*R^(3/4:ℝ))) + 2*C₀*(L*Z^2)

set_option maxHeartbeats 1200000 in
theorem high_price {a U B T C C₀ R L Z κ F P X W : ℝ}
    (ha : 0 ≤ a) (hU : 0 ≤ U) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hR : 0 < R) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hF : 1 ≤ F) (hP : 0 < P) (hp : P^2 ≤ F) (hX : F^32 ≤ X)
    (hlog : Real.log (B*T) ≤ κ*F) :
    modeBudget a U (3/4) B T C X R (L*W) C₀ + 2*C₀*(X*(L*W)*Z^2/P^2) ≤
      highPrice a U C C₀ R L Z κ * W * (X/P^2) := by
  have hX' := zero_lt_one.trans_le ((one_le_pow₀ hF).trans hX)
  obtain ⟨h₁,h₂⟩ := contour_room hF hP hp hX
  have hlog' : (1 + Real.log (B*T)^2) ≤ (1+κ^2)*F^2 := by
    have hm := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB hT)
    have he := pow_le_pow_left₀ hm hlog 2
    rw [mul_pow] at he
    linarith [one_le_pow₀ (n:=2) hF]
  let D := 180000*(C+U+1)*7+10
  have hD : 0 ≤ D := by unfold D; positivity
  unfold modeBudget highPrice
  rw [Real.mul_rpow hR.le hX'.le]
  calc
    _ ≤ 2*C₀ * (L*W*(D*((1+κ^2)*F^2))*X^sigma₀/2 +
        a*(L*W*(R^(3/4:ℝ)*X^(3/4:ℝ)))) + 2*C₀*(X*(L*W)*Z^2/P^2) := by
      change 2*C₀ * (L*W*(D*_)*_/2 + _) + _ ≤ _
      gcongr
    _ = 2*C₀ * (L*W*(D*(1+κ^2))*(F^2*X^sigma₀)/2 +
        a*(L*W*(R^(3/4:ℝ)*X^(3/4:ℝ)))) + 2*C₀*(X*(L*W)*Z^2/P^2) := by ring
    _ ≤ 2*C₀ * (L*W*(D*(1+κ^2))*(X/P^2)/2 +
        a*(L*W*(R^(3/4:ℝ)*(X/P^2)))) + 2*C₀*(X*(L*W)*Z^2/P^2) := by gcongr
    _ = _ := by unfold D; ring

end SarnakK.Hecke