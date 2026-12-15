module

public import Mathlib

/-!
# Detecting a norm power on the progression one modulo b

Adjacent logarithms have a positive gap bounded by 1/n. A nonzero
frequency would make that gap a nonzero multiple of a fixed period.
-/

@[expose] public section
namespace SarnakK.Frequency

private theorem integral_period {x : ℝ}
    (h : Complex.exp ((x : ℂ) * Complex.I) = 1) :
    ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  rw [← mul_assoc] at hk
  refine ⟨k,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact mul_right_cancel₀ Complex.I_ne_zero hk

theorem norm_power_test {b : ℕ} (hb : 0 < b) {t : ℝ}
    (h : ∀ n : ℕ, Complex.exp (((t * Real.log ((n : ℝ) * b + 1) : ℝ) : ℂ) * Complex.I) = 1) :
    t = 0 := by
  obtain ⟨n,hn₀⟩ := exists_nat_gt (|t| / (2 * Real.pi))
  have hn : 0 < (n : ℝ) := (div_nonneg (abs_nonneg t) Real.two_pi_pos.le).trans_lt hn₀
  let x := (n : ℝ) * b + 1
  let y := ((n : ℝ) + 1) * b + 1
  have hx : 0 < x := by unfold x; positivity
  have he : y = x + (b : ℝ) := by unfold x y; ring
  have hxy : x < y := by rw [he]; exact lt_add_of_pos_right _ (Nat.cast_pos.mpr hb)
  have hd := sub_pos.mpr (Real.log_lt_log hx hxy)
  have hu : Real.log y - Real.log x ≤ 1 / (n : ℝ) := by
    have hy := hx.trans hxy
    rw [← Real.log_div hy.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans ?_
    rw [he, add_div, div_self hx.ne', add_sub_cancel_left, div_le_div_iff₀ hx hn, one_mul]
    unfold x
    rw [mul_comm (b : ℝ)]
    exact le_add_of_nonneg_right zero_le_one
  have hs : |t * (Real.log y - Real.log x)| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg t)).trans_lt ?_
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hn]
    exact ((div_lt_iff₀ Real.two_pi_pos).mp hn₀).trans_eq (mul_comm _ _)
  obtain ⟨j,hj⟩ := integral_period (h n)
  obtain ⟨k,hk⟩ := integral_period (h (n + 1))
  rw [Nat.cast_add, Nat.cast_one] at hk
  change t * Real.log x = _ at hj
  change t * Real.log y = _ at hk
  have hgap : t * (Real.log y - Real.log x) = ((k - j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [mul_sub, hk, hj, Int.cast_sub, sub_mul]
  by_contra ht
  have hne : k - j ≠ 0 := by
    intro hzero
    rw [hzero, Int.cast_zero, zero_mul] at hgap
    exact mul_ne_zero ht hd.ne' hgap
  have h1 : (1 : ℝ) ≤ |((k - j : ℤ) : ℝ)| := by
    have hp : 0 < |k - j| := abs_pos.mpr hne
    exact_mod_cast (show (1 : ℤ) ≤ |k - j| by omega)
  rw [hgap, abs_mul, abs_of_pos Real.two_pi_pos] at hs
  exact hs.not_ge (le_mul_of_one_le_left Real.two_pi_pos.le h1)

end SarnakK.Frequency
