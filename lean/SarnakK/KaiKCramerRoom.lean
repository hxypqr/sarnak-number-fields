module

public import SarnakK.MixedKKaiCutoffRoom

/-!
# Size and error of the ideal sieve at the chosen cutoff
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open Filter Topology
open scoped Classical

theorem divisor_room (d : ℕ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, ((cutoff N)^d)^(depth N) ≤ N ∧
      ((cutoff N)^d)^(depth N) ≤ (⌈(N:ℝ)^((d:ℝ)/3)⌉₊)^2 := by
  filter_upwards [cutoff_spec,logN_tendsto.eventually
    (rpow_gap (by norm_num : (1/5:ℝ)<1) (3*d)),logN_tendsto.eventually
    (eventually_gt_atTop 0),eventually_gt_atTop 0] with N h hs hL hN
  let L := Real.log (N:ℝ)
  let Y := L ^ (1/10:ℝ)
  change 0 < L at hL
  change 3*d * L^(1/5:ℝ) ≤ L^(1:ℝ) at hs
  rw [Real.rpow_one,show L^(1/5:ℝ) = Y^2 by
    unfold Y
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num] at hs
  have ht : (depth N:ℝ) ≤ Y := h.2.1
  have hp : 0 < (cutoff N:ℝ) := by unfold cutoff; positivity
  have hlog : Real.log (cutoff N:ℝ) ≤ (depth N:ℝ) := by
    unfold cutoff
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])
  have hmain : ((((cutoff N)^d)^(depth N):ℕ):ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_rpow (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d))
      (Nat.cast_nonneg _)).trans ?_
    change _ ≤ 1/3 * L
    have ha := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (depth N)) ht 2) (Nat.cast_nonneg d)
    linarith only [ha,hs]
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp (hmain.trans ((Real.rpow_le_rpow_of_exponent_le ho
    (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))),le_trans ?_ (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)⟩
  exact Nat.cast_le (α:=ℝ) |>.mp (hmain.trans ((Real.rpow_le_rpow_of_exponent_le ho
    (by linarith : (1/3:ℝ) ≤ (d:ℝ)/3)).trans (Nat.le_ceil _)))

theorem error_room (b j d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      L^b * (2:ℝ)^d * ((2:ℝ)⁻¹^(depth N) * L^j) ≤ Real.exp (-(L^(1/20:ℝ))) := by
  filter_upwards [cutoff_spec,logN_tendsto.eventually
    (log_rpow_bound (by norm_num : (0:ℝ)<1/10) (8*(b+j+1:ℝ))),
    logN_tendsto.eventually (rpow_gap (by norm_num : (1/20:ℝ)<1/10) 8),
    logN_tendsto.eventually (eventually_ge_atTop ((2:ℝ)^d)),
    logN_tendsto.eventually (eventually_gt_atTop 0)] with N h hlog hs hd hL
  let L := Real.log (N:ℝ)
  let Y := L ^ (1/10:ℝ)
  change 0 < L at hL
  change 8*((b:ℝ)+j+1) * Real.log L ≤ Y at hlog
  change 8 * L^(1/20:ℝ) ≤ Y at hs
  have hy : Y ≤ 4*Real.log (cutoff N:ℝ) := h.2.2.1
  have hp : 0 < (cutoff N:ℝ) := by unfold cutoff; positivity
  have he : (2:ℝ)⁻¹^(depth N) = (cutoff N:ℝ)⁻¹ := by simp [cutoff]
  change L^b * (2:ℝ)^d * ((2:ℝ)⁻¹^(depth N) * L^j) ≤ Real.exp (-(L^(1/20:ℝ)))
  rw [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (pow_nonneg hL.le b)) (by positivity : 0 ≤ (cutoff N:ℝ)⁻¹ * L^j)).trans ?_
  change L^b * L * ((cutoff N:ℝ)⁻¹ * L^j) ≤ _
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_inv]
  linarith only [hs,hlog,hy]

end SarnakK.PrimeClasses.Kai.Cramer
