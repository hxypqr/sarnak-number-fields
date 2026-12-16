module

public import SarnakK.LawEntropyPowers

/-!
# Lower bounds for the rates at the two ends of the suffix
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

open EntropyScale
variable {u g ξ J : ℝ}

theorem row_rate_lower (x : ℝ) :
    Real.exp (20*x) ≤ (13/10:ℝ)^⌈100*x⌉₊ := by
  have hh : Real.exp (1/5) ≤ 13/10 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hh ⌈100*x⌉₊)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [Nat.le_ceil (100*x)]

theorem row_early_lower (hu : 1 ≤ u) (hg : u ≤ g) :
    u^20 ≤ g*(13/10:ℝ)^early u := by
  have hp := zero_lt_one.trans_le hu
  have h := row_rate_lower (Real.log u)
  rw [show 20 * Real.log u = ((20:ℕ):ℝ) * Real.log u by norm_num,
    Real.exp_nat_mul,Real.exp_log hp] at h
  exact h.trans (le_mul_of_one_le_left (by positivity) (hu.trans hg))

theorem row_final_lower (hu : 1 ≤ u) (hg : u ≤ g) :
    Real.exp (20*u) ≤ g*(13/10:ℝ)^depth u :=
  (row_rate_lower u).trans (le_mul_of_one_le_left (by positivity) (hu.trans hg))

theorem row_charge_prefix (hu : 10 ≤ u) (hξ : ξ ≤ u) (hg : u ≤ g) :
    ξ * slow u ^ 6 ≤ Real.exp (g * (13/10:ℝ)^early u) := by
  have hl : 1 ≤ u := by linarith
  have hs : ξ ≤ Real.exp (u^18) := hξ.trans ((le_self_pow₀ hl (by decide : 18 ≠ 0)).trans
    (by linarith only [Real.add_one_le_exp (u^18)]))
  rw [slow]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ Real.exp (u^18)^6)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  refine le_trans ?_ (row_early_lower hl hg)
  refine le_trans ?_ (pow_le_pow_right₀ hl (by decide : 19 ≤ 20))
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (by linarith : 7 ≤ u) (by positivity : 0 ≤ u^18)]

set_option maxHeartbeats 900000 in
theorem row_charge_suffix (hu : 10 ≤ u) (hξ : ξ ≤ u) (hg : u ≤ g)
    (hp : u^18 ≤ Real.exp u)
    (hJ : 0 < J) (ht : Real.log J ≤ Real.exp (7*u)) :
    ξ * slow u ^ 3 * J^6 ≤ Real.exp (g * (13/10:ℝ)^depth u) := by
  have hl : 1 ≤ u := by linarith
  have hs : ξ ≤ Real.exp (u^18) := hξ.trans ((le_self_pow₀ hl (by decide : 18 ≠ 0)).trans
    (by linarith only [Real.add_one_le_exp (u^18)]))
  rw [slow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ Real.exp (u^18)^3))
    (by positivity : 0 ≤ J^6)).trans ?_
  rw [← Real.exp_log hJ,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hp₁ : u^18 ≤ Real.exp (7*u) := hp.trans (Real.exp_le_exp.mpr (by linarith))
  have h₁ : 10 ≤ Real.exp (13*u) := by linarith only [hu,Real.add_one_le_exp (13*u)]
  calc
    _ ≤ 10 * Real.exp (7*u) := by linarith only [hp₁,ht]
    _ ≤ Real.exp (13*u) * Real.exp (7*u) :=
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = Real.exp (20*u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := row_final_lower hl hg

end SarnakK.OrdinaryLaw
