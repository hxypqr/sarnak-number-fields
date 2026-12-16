module

public import SarnakK.RaisingBridgeMarkRoom
public import SarnakK.CharBridgeWindow

/-! # Common analytic and smoothing ranges -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

def testRadius (d R : ℕ) (X : ℝ) := (X^(R+d+4))⁻¹

def smoothRadius (L Y : ℝ) := (96*L*Y)⁻¹

theorem low_gain (d : ℕ) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℝ, 0 < p → p ≤ Real.log X →
      p^(d+2)*(X^(-(d:ℝ)/64))^2 ≤ 1 := by
  have h := (isLittleO_log_rpow_rpow_atTop ((d+2:ℕ):ℝ)
    (by positivity : (0:ℝ) < (d:ℝ)/32)).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hx hX
  have hp := zero_lt_one.trans hX
  have hl := Real.log_pos hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),one_mul] at hx
  intro p hn hq
  have he : (X^(-(d:ℝ)/64))^2 = (X^((d:ℝ)/32))⁻¹ := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_neg hp.le]
    congr 1
    push_cast
    ring
  rw [he,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (pow_le_pow_left₀ hn.le hq _).trans hx

theorem test_radius_bounds (d R : ℕ) {X M L p Y : ℝ}
    (hX : 2 ≤ X) (_hM : 0 < M) (_hL : 0 < L) (hp : 0 < p) (hp' : p ≤ X)
    (hY : 0 < Y) (hY' : Y ≤ X) (h₀ : 2*(4+2*(d:ℝ)) ≤ X)
    (h₁ : 10*M*(96*L)^(d+1) ≤ X) :
    0 < testRadius d R X ∧ testRadius d R X ≤ 1/2 ∧
    (4+2*(d:ℝ))*X^R*testRadius d R X ≤ 1/2 ∧
    5/4*(8*testRadius d R X*M*((smoothRadius L Y)⁻¹)^(d+1)) ≤ p⁻¹ := by
  have hx : 1 ≤ X := by linarith
  have hu := zero_lt_one.trans_le hx
  unfold testRadius smoothRadius
  rw [inv_inv]
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hX.trans (le_self_pow₀ hx (by omega)))
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ = 2*(4+2*(d:ℝ))*X^R := by ring
      _ ≤ X*X^R := mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = X^(R+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hx (by omega)
  · rw [mul_pow]
    have he : 10*M*(96*L)^(d+1) * p * Y^(d+1) ≤ X^(R+d+4) := by
      calc
        _ ≤ X * X * X^(d+1) := by gcongr
        _ = X^(2+(d+1)) := by rw [pow_add X 2 (d+1),sq]
        _ ≤ _ := pow_le_pow_right₀ hx (by omega)
    field_simp
    linarith only [he]

structure WindowRanges (d R i u H : ℕ) (L X M : ℝ) : Prop where
  small : 8 ≤ (2:ℝ)^i
  order : i < u
  log : (2:ℝ)^i ≤ Real.log X
  positive : 0 < X
  side : 1 ≤ X / ((2^u:ℕ):ℝ)
  displacement : ((2^u:ℕ):ℝ) ≤ ((2:ℝ)^i)⁻¹*(H:ℝ)
  gain : ((2:ℝ)^i)^(d+2)*(X^(-(d:ℝ)/64))^2 ≤ 1
  radius_pos : 0 < testRadius d R X
  radius_half : testRadius d R X ≤ 1/2
  common : (4+2*(d:ℝ))*X^R*testRadius d R X ≤ 1/2
  tail : 5/4*(8*testRadius d R X*M*((smoothRadius L (X / ((2^u:ℕ):ℝ)))⁻¹)^(d+1)) ≤
    ((2:ℝ)^i)⁻¹

end SarnakK.PrimeTransfer
