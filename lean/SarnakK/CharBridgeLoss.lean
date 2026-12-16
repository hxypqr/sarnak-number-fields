module

public import SarnakK.CharBridgeSavings

/-! # Absorbing a fixed number of small prime marks -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter

theorem marked_low_cost (m N d j : ℕ) (hd : 0 < d) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ Y b U t : ℝ, 0 < Y → X ≤ Y^2 →
      0 ≤ b → 0 ≤ U → b ≤ (Real.log X)^m → U ≤ (Real.log X)^m →
      1 + |t| ≤ (Real.log X)^m →
        A * b^(3*d) * U^N * (1 + |t|)^(N+2) * (Y^d)^(15/16 : ℝ) *
          (((Real.log X)^(2*d))^(1/16:ℝ))^j ≤ (Y^d)^(31/32 : ℝ) := by
  filter_upwards [low_cost (m+j) N d hd A hA,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with X h hx
  intro Y b U t hy hXY hb hu hb' hu' ht
  have hl : 0 < Real.log X := zero_lt_one.trans_le hx
  have hpow : (Real.log X)^m ≤ (Real.log X)^(m+j) :=
    pow_le_pow_right₀ hx (by omega)
  have hroot : ((Real.log X)^(2*d))^(1/16:ℝ) ≤ (Real.log X)^(3*d) := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hx)
      (by norm_num : (1/16:ℝ) ≤ 1)).trans ?_
    rw [Real.rpow_one]
    exact pow_le_pow_right₀ hx (by omega)
  have hz : b * (Real.log X)^j ≤ (Real.log X)^(m+j) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hroot j)
    (by positivity)).trans ?_
  refine le_trans ?_ (h Y _ U t hy hXY (by positivity) hu hz (hu'.trans hpow) (ht.trans hpow))
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm j]
  exact le_of_eq (by ring)

theorem marked_normalize {X Y Z : ℝ} {d : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hXY : X ≤ Y^2) (h : Z ≤ (Y^d)^(31/32:ℝ)) :
    Z / Y^d ≤ X^(-(d:ℝ)/64) := by
  refine (low_normalize hY h).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hX hXY
    (by have := Nat.cast_nonneg (α:=ℝ) d; linarith : -(d:ℝ)/64 ≤ 0))
  rw [← Real.rpow_natCast_mul hY.le]
  apply le_of_eq
  congr 1
  push_cast
  ring

end SarnakK.Hecke
