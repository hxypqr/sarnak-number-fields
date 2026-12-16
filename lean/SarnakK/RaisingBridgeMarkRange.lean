module

public import SarnakK.HeckeBridgeMatched
public import SarnakK.RaisingBridgeTowerBase

/-!
# The logarithmic scale at the actual top side

Write H for the enlarged side and X for H times the common grid
radius. All constants in the comparison of log X with powers of
the prime radii can be fixed before choosing the cell or its mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def markPower (K : Type) [Field K] [NumberField K] (D : ℕ) : ℕ :=
  ((D+1)*2+1)*(Module.finrank ℚ K+1)

theorem tower_side_cap {i t J h : ℕ} (hJ : 2 ≤ J) (ht : t ≤ i) (hh : h ≤ 2^t) :
    towerSide i h (J-1) ≤ (2^i)^J := by
  rw [towerSide]
  have hb := hh.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ht)
  exact (Nat.mul_le_mul_left _ hb).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])

theorem tower_grid_small (K : Type) [Field K] [NumberField K] (D J : ℕ) (hJ : 2 ≤ J) :
    ∀ᶠ t : ℕ in atTop, ∀ {i h : ℕ}, t ≤ i → i ≤ D*t → h ≤ 2^t →
      (towerSide i h (J-1) : ℝ) ≤ gridRadius K t := by
  filter_upwards [gridRadius_power K (D*J)] with t ht
  intro i h hi hi' hh
  refine (Nat.cast_le.mpr (tower_side_cap hJ hi hh)).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  push_cast at ht
  rw [← pow_mul] at ht
  exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
    ((Nat.mul_le_mul_right J hi').trans_eq (by ring))).trans ht

variable {D t i u H : ℕ} {Y : ℝ}

set_option maxHeartbeats 750000 in
theorem matched_top_log (ht : 1 ≤ t) (s : MatchedScale K D t Y)
    (hh : 0 < H) (hsmall : (H : ℝ) ≤ gridRadius K t) :
    (2^(D*t) : ℝ)^2 ≤ Real.log (H*Y) ∧
      Real.log (H*Y) ≤ (2^t : ℝ)^(markPower K D) := by
  have hd : 0 < dK := Module.finrank_pos
  have hy := (Real.exp_pos _).trans_le s.lower
  have h₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hh
  have hlo := s.lower.trans (le_mul_of_one_le_left hy.le h₁)
  let n := (D+1)*(t+1)
  have hn : t ≤ n := (Nat.le_succ t).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
  have hm : (H:ℝ)*Y ≤ gridRadius K (n+1) := by
    refine (mul_le_mul (hsmall.trans (gridRadius_mono K hn)) s.upper.le hy.le
      (Real.exp_pos _).le).trans ?_
    rw [← sq]
    exact gridRadius_sq K n
  have he : 0 < (H:ℝ)*Y := by positivity
  constructor
  · have hl := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp,Nat.cast_pow,Nat.cast_ofNat] at hl
    exact (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by omega)).trans hl
  have hu := Real.log_le_log he hm
  rw [gridRadius,Real.log_exp,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine hu.trans ?_
  rw [markPower,pow_mul (2^t : ℝ),← pow_mul (2:ℝ) t]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
  unfold n
  have hb := Nat.mul_le_mul_left (D+1) (show t+1 ≤ 2*t by omega)
  linarith only [hb,ht]

theorem marked_double_log {X : ℝ} (hD : 1 < D)
    (hl : (2^(D*t) : ℝ)^2 ≤ Real.log X) :
    (t : ℝ) ≤ Real.log (Real.log X) := by
  have h := Real.log_le_log (by positivity) hl
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  have h₂ : 1 ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hD.le
  refine (le_mul_of_one_le_left (Nat.cast_nonneg t) hd).trans ?_
  exact (le_mul_of_one_le_left (by positivity) h₂).trans (le_trans (le_of_eq (by ring)) h)

end SarnakK.PrimeTransfer
