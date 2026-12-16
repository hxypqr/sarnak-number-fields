module

public import SarnakK.MixedKKaiSecond
public import SarnakK.MixedKKaiFirst

/-!
# The total coefficient losses in the two Vaughan tests are polylogarithmic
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

theorem moments_ceiling (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ I ∈ window K (ceilingNorm K N), ((divisors I).card:ℝ)^m / weight I) ≤
        Real.log (N:ℝ)^(1+2*2^m) := by
  obtain ⟨c,_,hc⟩ := divisor_moments K m
  filter_upwards [eventually_ge_atTop 1,logN_tendsto.eventually (eventually_ge_atTop 2),
    logN_tendsto.eventually (eventually_ge_atTop c),log_ceiling (K:=K)] with N hn hl hcl hh
  have hx : 1 ≤ ceilingNorm K N := one_le_pow₀ hn
  have hx' := Real.log_nonneg (show (1:ℝ) ≤ ceilingNorm K N by exact_mod_cast hx)
  have hlog : 1+Real.log (ceilingNorm K N:ℝ) ≤ Real.log (N:ℝ)^2 := by nlinarith
  refine (hc _ hx).2.trans ?_
  rw [pow_add,pow_one,pow_mul]
  exact mul_le_mul hcl (pow_le_pow_left₀ (by positivity) hlog _) (by positivity) (by linarith)

theorem costs (K : Type) [Field K] [NumberField K] (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ l t : Ideal (𝓞 K) → ℝ, Tail N k l t →
      let S := window K (ceilingNorm K N)
      coeffCost S weight l ≤ Real.log (N:ℝ)^(k*2+3) ∧
      coeffCost S weight t ≤ Real.log (N:ℝ)^9 := by
  filter_upwards [moments_ceiling K 0,moments_ceiling K 2] with N h₀ h₂ l t ht
  dsimp only
  constructor
  · rw [pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (by rw [pow_mul]; positivity))
    rw [pow_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun I hi => ?_
    rw [pow_zero,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht I hi).2.1 2)
      (weight_pos I hi).le
  refine le_trans (Finset.sum_le_sum fun I hi => ?_) h₂
  exact div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht I hi).2.2 2)
    (weight_pos I hi).le

theorem bilateral (e : Coordinates K) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ l t : Ideal (𝓞 K) → ℝ, Tail N k l t →
      ∀ W : 𝓞 K → ℂ, ‖pairing e N (secondSum N l t) W‖^4 ≤
        Real.log (N:ℝ)^((k*2+3+9)*2) * secondMass e N W := by
  filter_upwards [costs K k,logN_tendsto.eventually (eventually_ge_atTop 0)] with
    N h hl l t ht W
  obtain ⟨h₁,h₂⟩ := h l t ht
  refine (second_bound e ht W).trans ?_
  rw [pow_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (cost_nonneg weight_pos _) (cost_nonneg weight_pos _))
    (mul_le_mul h₁ h₂ (cost_nonneg weight_pos _) (pow_nonneg hl _)) 2)
    (secondMass_nonneg ..)

end SarnakK.PrimeClasses.Kai.Vaughan
