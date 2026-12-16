module

public import SarnakK.MixedKKaiCosts

/-!
# Uniform losses between two stretched exponential rates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def saving (N : ℕ) (b : ℝ) := Real.exp (-(level N b))

theorem saving_pos (N : ℕ) (b : ℝ) : 0 < saving N b := Real.exp_pos _

theorem saving_pow {a b : ℝ} (ha : 0 < a) (hab : a < b) (k m : ℕ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ)^k * saving N b ≤ (saving N a / 5)^m := by
  filter_upwards [logN_tendsto.eventually (eventually_ge_atTop 5),
    logN_tendsto.eventually (log_rpow_bound ha ((k+m:ℕ):ℝ)),
    logN_tendsto.eventually (rpow_gap hab ((m:ℝ)+1))] with N hL hk hm
  let L := Real.log (N:ℝ)
  have hl : 0 < L := (by norm_num : (0:ℝ)<5).trans_le hL
  rw [div_pow,le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hL m) (pow_nonneg hl.le k)) (saving_pos _ _).le).trans ?_
  rw [← pow_add]
  change L^(k+m) * Real.exp (-(L^b)) ≤ Real.exp (-(L^a))^m
  rw [← Real.exp_nat_mul,← Real.exp_log (pow_pos hl (k+m)),Real.log_pow,← Real.exp_add,
    Real.exp_le_exp]
  change ((k+m:ℕ):ℝ) * Real.log L ≤ L^a at hk
  change ((m:ℝ)+1) * L^a ≤ L^b at hm
  linarith

theorem saving_once {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ)^k * saving N b ≤ saving N a / 5 := by
  simpa only [pow_one] using saving_pow ha hab k 1

theorem saving_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, saving N b ≤ saving N a / 5 := by
  simpa only [pow_zero,one_mul] using saving_once ha hab 0

end SarnakK.PrimeClasses.Kai.Vaughan
