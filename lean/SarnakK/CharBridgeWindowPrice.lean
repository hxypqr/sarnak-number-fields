module

public import SarnakK.CharBridgePrice
public import SarnakK.CharBridgeArch

/-! # Putting the conductor and principal-ideal cuts into the marked window -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem price_log {X N P : ℝ} (d R j : ℕ) (hN : 1 ≤ N) (hx : 2048*N ≤ X)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ P) (hp : P ≤ Real.log X) :
    Real.log ((2*(j:ℝ))*(1024*N*(testRadius d R X)⁻¹)) ≤
      ((R+d+4+2:ℕ):ℝ)*Real.log X := by
  have hN' := zero_lt_one.trans_le hN
  have hX : 0 < X := by linarith
  have ha : (j:ℝ) ≤ X := hj'.trans (hp.trans ((Real.log_le_sub_one_of_pos hX).trans (by linarith)))
  rw [testRadius,inv_inv,← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  rw [pow_add X (R+d+4),sq,show 2*(j:ℝ)*(1024*N*X^(R+d+4)) =
    X^(R+d+4) * ((2048*N)*j) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hx ha (by positivity) hX.le) (by positivity)

theorem window_price {a b B J i u H j d R : ℕ} {X N A U C C₀ L : ℝ}
    (hd : 0 < d) (hb : 32 ≤ b) (hN : 1 ≤ N)
    (hX : 2048*N ≤ X) (h₄ : 4 ≤ Real.log X) (hw : MarkedWindow a b B J i u H X)
    (hj : 0 < j) (hj' : j ≤ 2^i) (hA : 0 ≤ A) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (Z : ℝ) (m : ℕ) :
    (j:ℝ)^d < ((2:ℝ)⁻¹)^d * ((2:ℝ)^u)^d ∧
    modeBudget A U (3/4) (2*j) (1024*N*(testRadius d R X)⁻¹) C (((2:ℝ)^u)^d)
          (2^d) (L*((u:ℝ)+1)^m) C₀ +
        2*C₀*(((2:ℝ)^u)^d*(L*((u:ℝ)+1)^m)*Z^2/((2:ℝ)^i)^2) ≤
      highPrice A U C C₀ (2^d) L Z ((R+d+4+2:ℕ):ℝ) * ((u:ℝ)+1)^m *
        (((2:ℝ)^u)^d / ((2:ℝ)^i)^2) := by
  have h₁ : 1 ≤ Real.log X := by linarith
  have hP : (2:ℝ)^i ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num : (2:ℕ) ≠ 0)).trans hw.small_upper
  have hQ : (Real.log X)^32 ≤ (2:ℝ)^u :=
    (pow_le_pow_right₀ h₁ hb).trans hw.large_lower
  have hj₂ : (j:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hj'
  constructor
  · rw [← mul_pow]
    apply pow_lt_pow_left₀ _ (by positivity) hd.ne'
    have h₂ := (pow_le_pow_right₀ h₁ (by norm_num : 2 ≤ (32:ℕ))).trans hQ
    nlinarith
  · have hX' : 1 ≤ X := by linarith
    have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
    refine high_price hA hU (by linarith) ?_ hC hC₀ (by positivity) hL (by positivity) h₁
      (by positivity) hw.small_upper (hQ.trans (le_self_pow₀
        (one_le_pow₀ (by norm_num)) hd.ne')) (price_log d R j hN hX hj hj₂ hP)
    rw [testRadius,inv_inv]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hX')

end SarnakK.PrimeTransfer