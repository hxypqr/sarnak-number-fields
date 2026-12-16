module

public import Mathlib

/-! # Absorbing the polynomial losses in the low-frequency range -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter

theorem low_cost (m N d : ℕ) (hd : 0 < d) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ Y b U t : ℝ, 0 < Y → X ≤ Y^2 →
      0 ≤ b → 0 ≤ U → b ≤ (Real.log X)^m → U ≤ (Real.log X)^m →
      1 + |t| ≤ (Real.log X)^m →
        A * b^(3*d) * U^N * (1 + |t|)^(N+2) * (Y^d)^(15/16 : ℝ) ≤
        (Y^d)^(31/32 : ℝ) := by
  let k := m*(3*d) + m*N + m*(N+2)
  have hc : 0 < A + 1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1/64)).bound
    (inv_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hx hX
  have hp := zero_lt_one.trans hX
  have hl := Real.log_pos hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hx
  have hlog : A * (Real.log X)^k ≤ X ^ (1/64:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg hl.le _)).trans ?_
    exact (mul_le_mul_of_nonneg_left hx hc.le).trans_eq (mul_inv_cancel_left₀ hc.ne' _)
  intro Y b U t hY hXY hb hu hb' hu' ht
  have hy : 1 ≤ Y := by nlinarith
  have hscale : X ^ (1/64:ℝ) ≤ (Y^d)^(1/32:ℝ) := by
    have hh : X ≤ (Y^d)^2 := hXY.trans (pow_le_pow_left₀ hY.le (le_self_pow₀ hy hd.ne') 2)
    refine (Real.rpow_le_rpow hp.le hh (by norm_num : (0:ℝ)≤1/64)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (pow_nonneg hY.le _)]
    norm_num
  have hm : A * b^(3*d) * U^N * (1 + |t|)^(N+2) ≤ A * (Real.log X)^k := by
    calc
      _ ≤ A * ((Real.log X)^m)^(3*d) * ((Real.log X)^m)^N * ((Real.log X)^m)^(N+2) := by
        gcongr
      _ = _ := by simp only [k,pow_add,pow_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hm.trans (hlog.trans hscale)) (by positivity :
      0 ≤ (Y^d)^(15/16 : ℝ))).trans_eq ?_
  rw [← Real.rpow_add (pow_pos hY _)]
  norm_num

theorem low_normalize {Y Z : ℝ} {d : ℕ} (hY : 0 < Y) (h : Z ≤ (Y^d)^(31/32:ℝ)) :
    Z / Y^d ≤ Y^(-(d:ℝ)/32) := by
  rw [div_le_iff₀ (pow_pos hY _)]
  refine h.trans_eq ?_
  rw [← Real.rpow_natCast_mul hY.le,← Real.rpow_natCast Y d,← Real.rpow_add hY]
  congr 1
  ring

end SarnakK.Hecke
