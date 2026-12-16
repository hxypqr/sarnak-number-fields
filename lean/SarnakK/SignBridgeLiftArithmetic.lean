module

public import SarnakK.SignBridgeLiftScales

/-!
# Arithmetic of polynomial prices and lower bounds
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

theorem Upper.mul (h : Upper B N x i j) (g : Upper B N y u v) :
    Upper B N (x*y) (i+u) (j+v) := by
  refine ⟨h.scale,mul_nonneg h.nonneg g.nonneg,(mul_le_mul h.bound g.bound g.nonneg
    (h.nonneg.trans h.bound)).trans_eq ?_⟩
  rw [zpow_add₀ h.scale.pos.ne',zpow_add₀ h.scale.nonempty.ne']
  ring

theorem Lower.mul (h : Lower B N x i j) (g : Lower B N y u v) :
    Lower B N (x*y) (i+u) (j+v) := by
  refine ⟨h.scale,?_⟩
  rw [zpow_add₀ h.scale.pos.ne',zpow_add₀ h.scale.nonempty.ne',mul_mul_mul_comm]
  exact mul_le_mul h.bound g.bound
    (mul_nonneg (zpow_nonneg h.scale.pos.le _) (zpow_nonneg h.scale.nonempty.le _)) h.pos.le

theorem Upper.div (h : Upper B N x i j) (g : Lower B N y u v) :
    Upper B N (x/y) (i-u) (j-v) := by
  refine ⟨h.scale,div_nonneg h.nonneg g.pos.le,(div_le_div₀ (h.nonneg.trans h.bound) h.bound
    (mul_pos (zpow_pos h.scale.pos _) (zpow_pos h.scale.nonempty _)) g.bound).trans_eq ?_⟩
  rw [zpow_sub₀ h.scale.pos.ne',zpow_sub₀ h.scale.nonempty.ne',div_mul_div_comm]

theorem Lower.div (h : Lower B N x i j) (g : Upper B N y u v) (hy : 0 < y) :
    Lower B N (x/y) (i-u) (j-v) := by
  refine ⟨h.scale,?_⟩
  rw [zpow_sub₀ h.scale.pos.ne',zpow_sub₀ h.scale.nonempty.ne',div_mul_div_comm]
  exact div_le_div₀ h.pos.le h.bound hy g.bound

theorem Upper.pow (h : Upper B N x i j) (n : ℕ) : Upper B N (x^n) (i*n) (j*n) := by
  refine ⟨h.scale,pow_nonneg h.nonneg _,(pow_le_pow_left₀ h.nonneg h.bound n).trans_eq ?_⟩
  simp only [mul_pow,zpow_mul,zpow_natCast]

theorem Lower.pow (h : Lower B N x i j) (n : ℕ) : Lower B N (x^n) (i*n) (j*n) := by
  refine ⟨h.scale,?_⟩
  simp only [zpow_mul,zpow_natCast,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (zpow_nonneg h.scale.pos.le _)
    (zpow_nonneg h.scale.nonempty.le _)) h.bound n

theorem Upper.add (h : Upper B N x i j) (g : Upper B N y u j) :
    Upper B N (x+y) (max i u + 1) j := by
  have hx := h.bound.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h.scale.base.le (le_max_left i u)) (zpow_nonneg h.scale.nonempty.le j))
  have hy := g.bound.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h.scale.base.le (le_max_right i u)) (zpow_nonneg h.scale.nonempty.le j))
  refine ⟨h.scale,add_nonneg h.nonneg g.nonneg,(add_le_add hx hy).trans ?_⟩
  rw [← two_mul,zpow_add₀ h.scale.pos.ne',zpow_one,mul_comm (B^max i u) B,mul_assoc B]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 1000).trans h.scale.large)
    (h.nonneg.trans hx)

theorem Lower.min (h : Lower B N x i j) (g : Lower B N y u j) :
    Lower B N (min x y) (min i u) j := by
  have hl := zpow_nonneg h.scale.nonempty.le j
  exact ⟨h.scale,le_min ((mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h.scale.base.le (min_le_left i u)) hl).trans h.bound)
      ((mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ h.scale.base.le (min_le_right i u)) hl).trans g.bound)⟩

end Pricing

end SarnakK.SimLift
