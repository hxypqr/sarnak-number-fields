module

public import SarnakK.SignBridgeLiftScheme
public import SarnakK.SignBridgeLiftFee

/-!
# An absolute polynomial exponent for the complete combinatorial lifting budget
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open Pricing

set_option maxHeartbeats 1200000 in
theorem cost_scheme : CostScheme 1000000 := by
  intro n N W k J b d L C ε t M hM hW hk hj hJ hb hd hC hCM ht htm hN hL he he'
  let D := M*((n:ℝ)+1)
  have hm : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 1000).trans hM
  have hMD : M ≤ D := le_mul_of_one_le_right (zero_le_one.trans hm)
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hn : (n:ℝ) ≤ D := (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hm)
  have s : Scale D N := by
    refine ⟨hM.trans hMD,?_⟩
    rw [show (1000000:ℤ) = ((1000000:ℕ):ℤ) by decide,zpow_natCast]
    exact hN
  have hB := s.less hM hMD
  have hv : Lower D N L 1000000 0 := by
    refine ⟨s,?_⟩
    rw [zpow_zero,mul_one,show (1000000:ℤ) = ((1000000:ℕ):ℤ) by decide,zpow_natCast]
    exact hL
  have hu : Upper D N ε (-1000000) 0 := by
    refine ⟨s,he,?_⟩
    rw [zpow_zero,mul_one,show (-1000000:ℤ) = -((1000000:ℕ):ℤ) by decide,
      zpow_neg,zpow_natCast]
    exact he'
  have H := floors (hB.up hC.le hCM) hC (hB.inverted ht htm)
  exact ⟨seed M,rate D,H.round hMD (s.up (Nat.cast_nonneg _) hn) hv hu,
    H.toll hMD hu hW hk hj hJ hb hd,H.persistent⟩

end SarnakK.SimLift
