module

public import SarnakK.SeedPrepared

/-!
# Simultaneous choice of the two cutoffs
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

/-- Use n to index the degree m = 2^n and ℓ for the deviation.
The fixed constant R is allowed to depend on the number of queries. -/
structure Suitable (n R ℓ : ℕ) (α : ℝ) : Prop where
  large : 8 ≤ ℓ
  start : R+6 ≤ n
  left : ((R:ℝ)+4)*ℓ ≤ α*n
  right : α*n+1 ≤ ((R:ℝ)+5)*ℓ
  width : (R+6)*ℓ ≤ 2^n
  small : (α*n+1)^(R+2) ≤ (2:ℝ)^n

def deviation (R : ℕ) (α : ℝ) (n : ℕ) := ⌊α*n / ((R:ℝ)+4)⌋₊

theorem deviation_tendsto (R : ℕ) {α : ℝ} (ha : 0 < α) :
    Tendsto (deviation R α) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_div_const (by positivity))

theorem scaled_pow_eventually (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C*n)^k ≤ (2:ℝ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).const_mul (C^k)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C^k * ((n:ℝ)^k / 2^n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity),one_mul,← mul_pow] at hn
  exact hn.le

theorem suitable_eventually (R : ℕ) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, Suitable n R (deviation R α n) α := by
  filter_upwards [(deviation_tendsto R ha).eventually (eventually_ge_atTop (R+8)),
    eventually_ge_atTop (R+6),scaled_pow_eventually (((R:ℝ)+6)*α) 1,
    scaled_pow_eventually (α+1) (R+2)] with n hd hn hw hp
  let ℓ := deviation R α n
  change R+8 ≤ ℓ at hd
  have hd' : (R:ℝ)+8 ≤ ℓ := by exact_mod_cast hd
  have hpos : 0 < (R:ℝ)+4 := by positivity
  have hl : (ℓ:ℝ) * ((R:ℝ)+4) ≤ α*n :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have hu : α*n < ((ℓ:ℝ)+1) * ((R:ℝ)+4) :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  refine ⟨by omega,hn,by linarith only [hl],by linarith only [hd',hu],?_,?_⟩
  · rw [pow_one,mul_assoc] at hw
    have hl' : (ℓ:ℝ) ≤ α*n := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have h := (mul_le_mul_of_nonneg_left hl' (show 0 ≤ (R:ℝ)+6 by positivity)).trans hw
    exact_mod_cast h
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [hn']) _).trans hp

end SarnakK.Seed
