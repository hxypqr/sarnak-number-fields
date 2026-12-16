module

public import SarnakK.SeedDomain
public import SarnakK.SeedMessageCost

/-!
# Logarithmic cost of storing one sampled position
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {m : ℕ} {R : ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)

def queryBits (e : Coordinates K) (m : ℕ) :=
  Real.log ((Fintype.card ↥(querySites e m):ℝ) * 2 + 1)

theorem queryBits_nonneg (e : Coordinates K) (m : ℕ) : 0 ≤ queryBits e m :=
  Real.log_nonneg (by simp)

theorem querySites_card (e : Coordinates K) (m : ℕ) :
    (Fintype.card ↥(querySites e m):ℝ) ≤ (7:ℝ)^dK * (normScale K m:ℝ)^2 := by
  rw [Fintype.card_coe,querySites,centredBox_card,Nat.cast_pow,← radius_real_pow,
    ← pow_mul,Nat.mul_comm dK 2,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have ht : (1:ℝ) ≤ radius m := by exact_mod_cast (radius_pos m)
  linarith only [one_le_pow₀ ht (n:=2),
    Nat.floor_le (show 0 ≤ 3*(radius m:ℝ)^2 by positivity)]

def queryConstant (K : Type) [Field K] [NumberField K] :=
  Real.log 3 + (Module.finrank ℚ K:ℝ) * Real.log 7

theorem queryBits_le (e : Coordinates K) {m : ℕ} (hm : 4 ≤ m)
    (hq : queryConstant K ≤ m) (hb : 4*Real.log (base K) ≤ (m:ℝ)) :
    queryBits e m ≤ (m:ℝ)^7 := by
  have hx : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hM : 1 ≤ (m:ℝ) := by linarith
  have hN := scale_one K m
  have h₁ : 1 ≤ (7:ℝ)^dK * (normScale K m:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN)
  have h₂ : Real.log (normScale K m) ≤ (m:ℝ)^6 := by
    apply le_trans _ (cap_log (show 1 ≤ m by omega) hb)
    apply Real.log_le_log (zero_lt_one.trans_le hN)
    rw [cap_scale]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (by exact_mod_cast (base_gt K).le))
  unfold queryBits
  apply le_trans (Real.log_le_log (by positivity) (show (Fintype.card ↥(querySites e m):ℝ) * 2 + 1 ≤
    3 * ((7:ℝ)^dK * (normScale K m:ℝ)^2) by linarith only [h₁,querySites_card e m]))
  have hQ := zero_lt_one.trans_le hN
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  unfold queryConstant at hq
  have h6 : (m:ℝ) ≤ (m:ℝ)^6 := by
    simpa using pow_le_pow_right₀ hM (show 1 ≤ (6:ℕ) by decide)
  push_cast
  nlinarith only [h₂,hq,h6,mul_le_mul_of_nonneg_right hx (show 0 ≤ (m:ℝ)^6 by positivity)]

end SarnakK.Seed
