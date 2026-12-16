module

public import SarnakK.SeedMessageLog

/-!
# Geometric room between the norm scale and the weight cap
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

def allowance (m : ℕ) := Real.exp ((m:ℝ)^2)

theorem allowance_one (m : ℕ) : 1 ≤ allowance m :=
  Real.one_le_exp (sq_nonneg _)

theorem allowance_linear (m : ℕ) : (m:ℝ) ≤ allowance m := by
  unfold allowance
  nlinarith only [Real.add_one_le_exp ((m:ℝ)^2),sq_nonneg ((m:ℝ)-1)]

theorem power_allowance {m n : ℕ} (he : m = 2^n) (hn : 4 ≤ n)
    {k : ℕ} (hk : k ≤ 4*m) :
    (m:ℝ)^k ≤ allowance m := by
  have hm : 0 < (m:ℝ) := by rw [he]; positivity
  have hL := dyadic_log_bound he hn
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [he]; positivity)
  apply (pow_le_pow_right₀ h1 hk).trans
  rw [← Real.exp_log (pow_pos hm (4*m)),Real.log_pow,allowance,Real.exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hL hm.le]

theorem allowance_norm (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 2 ≤ m) :
    (allowance m)^8 ≤ (normScale K m:ℝ) := by
  have hb : 2 ≤ base K := base_gt K
  have hB : (2:ℝ) ≤ base K := by exact_mod_cast hb
  have hl : (1:ℝ)/2 ≤ Real.log (base K) := by
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hB,Real.log_two_gt_d9]
  have h3 : (8:ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast (show 2^3 ≤ m^3 from Nat.pow_le_pow_left hm _)
  rw [allowance,← Real.exp_nat_mul,normScale,Nat.cast_pow,
    ← Real.exp_log (pow_pos (by linarith : 0 < (base K:ℝ)) (2*m^5)),Real.log_pow,Real.exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)^5 by positivity)]

theorem cap_scale (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (normCap K m:ℝ) = (normScale K m:ℝ) * (base K:ℝ)^2 := by
  rw [normCap,normScale,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

theorem cap_log {K : Type} [Field K] [NumberField K] {m : ℕ} (hm : 1 ≤ m)
    (hb : 4*Real.log (base K) ≤ (m:ℝ)) :
    Real.log (normCap K m) ≤ (m:ℝ)^6 := by
  rw [normCap,Nat.cast_pow,Real.log_pow]
  push_cast
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ 4*(m:ℝ)^5 * Real.log (base K) :=
      mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ h1 (n:=5)])
        (Real.log_natCast_nonneg _)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (m:ℝ)^5 by positivity)]

end SarnakK.Seed
