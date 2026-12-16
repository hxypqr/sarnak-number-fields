module

public import SarnakK.Amplification

/-!
# Normalization of the level scores

Each step contributes one ratio to the denominator. Through level J
the ratios are bounded below by q / 2. With q = δ² this gives a
single polynomial bound for all normalized scores through that level.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Amplification

def divisor (t q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => divisor t q j * ratio t q (j + 1)

@[simp] theorem divisor_zero (t q : ℝ) : divisor t q 0 = 1 := rfl

theorem divisor_succ (t q : ℝ) (j : ℕ) :
    divisor t q (j + 1) = divisor t q j * ratio t q (j + 1) := rfl

@[simp] theorem divisor_one (t q : ℝ) : divisor t q 1 = q := by
  simp [divisor, ratio]

theorem divisor_pred_mul_ratio {t q : ℝ} {j : ℕ} (hj : 0 < j) :
    divisor t q (j - 1) * ratio t q j = divisor t q j := by
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ j => rfl

theorem ratio_succ {t q : ℝ} {j : ℕ} (hj : 0 < j) :
    ratio t q (j + 1) = (1 - 2 * t) * ratio t q j := by
  have h : (1 - 2 * t) ^ (j + 1 - 1) = (1 - 2 * t) ^ (j - 1) * (1 - 2 * t) := by
    rw [← pow_succ, show j + 1 - 1 = j - 1 + 1 from by omega]
  unfold ratio
  rw [h]
  ring

theorem divisor_pos {t q : ℝ} (ht' : t ≤ 1 / 8) (hq : 0 < q) (j : ℕ) :
    0 < divisor t q j := by
  have hb : 0 < 1 - 2 * t := by linarith
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [divisor_succ, ratio]
    exact mul_pos ih (mul_pos hq (pow_pos hb _))

theorem divisor_lower {t q : ℝ} {j J : ℕ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (hq : 0 < q) (hJ : 4 * (J : ℝ) * t ≤ 1) (hj : j ≤ J) :
    (q / 2) ^ j ≤ divisor t q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, divisor_succ]
    exact mul_le_mul (ih (Nat.le_of_succ_le hj)) (ratio_lower ht ht' hq hJ hj)
      (by positivity) (divisor_pos ht' hq j).le

theorem score_le {t δ C x : ℝ} {j J : ℕ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hJ : 4 * (J : ℝ) * t ≤ 1) (hj : j ≤ J)
    (hx : x ≤ C) (hc : 0 ≤ C) :
    x / divisor t (δ ^ 2) j ≤ (C * 2 ^ J) / δ ^ (2 * J) := by
  have hq := sq_pos_of_pos hd
  have hb : δ ^ 2 / 2 ≤ 1 := by linarith only [pow_le_one₀ (n := 2) hd.le hd']
  have hl : (δ ^ 2 / 2) ^ J ≤ divisor t (δ ^ 2) j :=
    (pow_le_pow_of_le_one (by positivity) hb hj).trans (divisor_lower ht ht' hq hJ hj)
  calc
    _ ≤ C / divisor t (δ ^ 2) j :=
      div_le_div_of_nonneg_right hx (divisor_pos ht' hq j).le
    _ ≤ C / ((δ ^ 2 / 2) ^ J) := div_le_div_of_nonneg_left hc (by positivity) hl
    _ = _ := by rw [div_pow, div_div_eq_mul_div, pow_mul]

end SarnakK.Amplification
