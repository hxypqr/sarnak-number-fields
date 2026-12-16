module

public import SarnakK.PrefixBridgePeriodCost
public import SarnakK.SeedStart

/-!
# The resolving period fits before the first entropy layer
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {n : ℕ} {Z ε : ℝ}

theorem normCap_ge (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 2 ≤ m) :
    (m:ℝ) ≤ (normCap K m:ℝ) := by
  have hh := allowance_norm K hm
  have he : allowance m ≤ (allowance m)^8 := by
    simpa using pow_le_pow_right₀ (allowance_one m) (show 1 ≤ (8:ℕ) by decide)
  apply ((allowance_linear m).trans (he.trans hh)).trans
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (lt_trans zero_lt_one (base_gt K))
    (Nat.le_add_right _ 2))

theorem Start.period_cost (s : Start e T U n Z ε) {c : ℝ} (hc : PrefixIdealBound K c)
    (hc₀ : 1 ≤ c) (hlarge : 2+4*c ≤ (2:ℝ)^n) :
    1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η):ℝ)) ≤
      (normCap K s.P.D.m:ℝ)^3 := by
  let H := (normCap K s.P.D.m:ℝ)
  have hM : 2+4*c ≤ H := (s.P.to_order hlarge).trans (normCap_ge K s.P.valid)
  have hH : 1 ≤ H := by linarith
  have h₀ : 0 < (Ideal.absNorm (s.P.D.period s.η):ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (s.P.D.period_ne s.η)))
  have hp := prefix_period_cost s.P s.η hc hH le_rfl
  have hh := Real.log_le_self (show 0 ≤ 2*H by linarith)
  have hz : 0 ≤ 2*c*H := by
    have : 0 ≤ c := by linarith
    positivity
  rw [Real.log_mul (by norm_num) h₀.ne']
  change _ ≤ H^3
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith only [hp,hl,mul_le_mul_of_nonneg_left hh hz,one_le_pow₀ hH (n:=2),
    mul_le_mul_of_nonneg_right hM (sq_nonneg H)]

theorem start_period_eventually (e : Coordinates K) (T : ℕ → ℝ) (U : Ultrafilter ℕ)
    (Z ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Start e T U n Z ε,
      1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η):ℝ)) ≤
        (normCap K s.P.D.m:ℝ)^3 := by
  obtain ⟨c,hc,h⟩ := prefix_ideal_count K
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (2+4*c))] with n hn s
  exact s.period_cost h hc hn

end SarnakK.Seed
