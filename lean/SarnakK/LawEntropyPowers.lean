module

public import SarnakK.LawEntropyPlan
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary growth estimates for the plan
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyScale
open Filter Topology CellLaw

def slow (u : ℝ) := Real.exp (u^18)
def initial (n : ℕ) := 64 * ((2:ℕ)^n)^5

theorem power_two (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k ≤ (2:ℝ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ)<2 by norm_num)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n:ℝ)^k / 2^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact hn.le

theorem power_log {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∀ᶠ u : ℝ in atTop, C * (Real.log u)^k ≤ u := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (inv_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with u hu h₁
  have hp := zero_lt_one.trans h₁
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg (Real.log_pos h₁).le _),
    Real.norm_of_nonneg hp.le] at hu
  exact (mul_le_mul_of_nonneg_left hu hc.le).trans_eq (mul_inv_cancel_left₀ hc.ne' _)

theorem power_exp (C : ℝ) (k : ℕ) :
    ∀ᶠ u : ℝ in atTop, C * u^k ≤ Real.exp u := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with u hu
  change C * (u^k * Real.exp (-u)) < 1 at hu
  rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul] at hu
  exact hu.le

theorem initial_lower (n : ℕ) : (2:ℝ)^n ≤ initial n := by
  have h : (2:ℕ)^n ≤ ((2:ℕ)^n)^5 := le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide)
  exact_mod_cast h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))

theorem initial_log :
    ∀ᶠ n : ℕ in atTop, Real.log (initial n : ℝ) ≤ 5 * n := by
  filter_upwards [eventually_ge_atTop (64:ℕ)] with n hn
  have h₁ : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold initial
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have h₂ : Real.log 2 ≤ 4/5 := by linarith [Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]

variable {u : ℝ}

theorem width_le (hl : 1 ≤ Real.log u) : (width u:ℝ) ≤ 6 * Real.log u := by
  unfold width
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * Real.log u)]

theorem count_le (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) :
    (slotCount u : ℝ) ≤ 606 * u^2 := by
  have h₀ : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu)).trans
    (by linarith)
  rw [show slotCount u = depth u * width u from rfl,Nat.cast_mul]
  refine (mul_le_mul (depth_le hu) ((width_le hl).trans (by linarith : 6 * Real.log u ≤ 6 * u))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem quota_le (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) (i : ℕ) :
    quota u i ≤ 606^6 * u^12 := by
  unfold quota
  split
  · have h : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu)).trans
      (by linarith)
    refine (pow_le_pow_left₀ (zero_le_one.trans hl) h 10).trans ?_
    exact (pow_le_pow_right₀ hu (by decide : 10 ≤ 12)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · refine (pow_le_pow_left₀ (by positivity) (count_le hu hl) _).trans_eq ?_
    rw [mul_pow,← pow_mul]

def meshCoeff (d : ℕ) (C : ℝ) := C * (1+4*(d:ℝ)) * 606 + 3

theorem mesh_le (d : ℕ) (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) {C : ℝ} (hc : 0 ≤ C) :
    (meshSize d C u : ℝ) ≤ meshCoeff d C * u^2 := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (1+4*(d:ℝ)) * slotCount u)
  rw [meshSize,Nat.cast_add,Nat.cast_ofNat,meshCoeff]
  nlinarith only [h,mul_le_mul_of_nonneg_left (count_le hu hl)
    (by positivity : 0 ≤ C * (1+4*(d:ℝ))),one_le_pow₀ (n := 2) hu]

theorem mesh_ge {C : ℝ} (hc : 2 ≤ C) {d : ℕ} (hd : 1 ≤ d) (u : ℝ) :
    10 * slotCount u ≤ meshSize d C u := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : 10 ≤ C * (1+4*(d:ℝ)) := by nlinarith
  have ht : ((10 * slotCount u : ℕ) : ℝ) ≤ ⌈C*(1+4*(d:ℝ))*slotCount u⌉₊ := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (Nat.le_ceil _)
  exact (Nat.cast_le.mp ht).trans (Nat.le_add_right _ 2)

end SarnakK.OrdinaryLaw.EntropyScale
