module

public import SarnakK.RowBridgePrimeCost
public import SarnakK.PrefixBridgeSlice

/-!
# Uniform geometric and arithmetic constants for every large top ball
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

/-- The pointwise condition in this structure is automatic with one
constant multiple of 1+log N as slow scale. -/
structure RowBounds (A : RowAnalysis e) (P : BallSupply K) (N : ℕ) (M : ℝ) : Prop where
  positive : 0 < N
  start : A.threshold ≤ N
  slow : 8 ≤ M
  constants : max A.d₀ A.d₁ ≤ M
  packing : A.c ≤ M
  degree : Module.finrank ℚ K * Real.log 4 ≤ M
  padding : 2 * (6 * (prefixPadding e : ℝ))^dK ≤ M
  doubling : 2 * (2:ℝ)^dK ≤ M
  log : Real.log N ≤ M
  dense : 2 * (N : ℝ)^dK ≤ M * Fintype.card ↥(P.T N)
  log_band : Real.log (Fintype.card ↥(P.T N)) ≤ M

set_option maxHeartbeats 1200000 in
theorem RowAnalysis.sufficient (A : RowAnalysis e) (P : BallSupply K) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ M : ℝ, κ * (1 + Real.log n) ≤ M → RowBounds A P n M := by
  obtain ⟨k,hk,h⟩ := A.prime_cost P (D := 2) le_rfl
  let κ := k + 8 + max A.d₀ A.d₁ + A.c + Module.finrank ℚ K * Real.log 4 +
    2 * (6 * (prefixPadding e : ℝ))^dK + 2 * (2:ℝ)^dK
  have hd : 0 ≤ max A.d₀ A.d₁ := A.pos₀.le.trans (le_max_left _ _)
  have hc := A.pos
  have hg : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log 4 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hb : 0 ≤ 2 * (6 * (prefixPadding e : ℝ))^dK := by positivity
  have hp : 0 ≤ 2 * (2:ℝ)^dK := by positivity
  have hκ : k ≤ κ := by unfold κ; linarith
  refine ⟨κ,hk.trans hκ,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A.threshold)]
    with n hn hn' hstart
  intro M hM
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast show 1 ≤ n from hn')
  have hm := (le_mul_of_one_le_right ((zero_le_one.trans hk).trans hκ)
    (le_add_of_nonneg_right hl)).trans hM
  have hkg : k * Real.log n ≤ M := (mul_le_mul hκ
    (le_add_of_nonneg_left zero_le_one) hl ((zero_le_one.trans hk).trans hκ)).trans hM
  obtain ⟨hdn,hlog⟩ := hn M hkg
  refine ⟨hn',hstart,?_,?_,?_,?_,?_,?_,(le_mul_of_one_le_left hl hk).trans hkg,hdn,hlog⟩
  all_goals unfold κ at hm; linarith

end SarnakK.OrdinaryLaw
