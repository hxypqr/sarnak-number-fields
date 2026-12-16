module

public import SarnakK.RowBridgeChecks
public import SarnakK.BallSupply

/-!
# One slow scale for the size of the top prime band
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

open Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 900000 in
/-- Once the top prime generators come from a fixed admissible ball,
both Z/m and log(m) are covered by a constant times log(N). -/
theorem RowAnalysis.prime_cost (A : RowAnalysis e) (P : BallSupply K)
    {D : ℝ} (hD : 2 ≤ D) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, κ * Real.log n ≤ M →
      D * (n : ℝ)^dK ≤ M * Fintype.card ↥(P.T n) ∧
      Real.log (Fintype.card ↥(P.T n)) ≤ M := by
  obtain ⟨b,hb,h⟩ := P.lower
  have hD' : 0 < D := by linarith
  have hc := A.count_ge
  let κ := max 1 (max (D/b) (A.C * D + dK))
  have hk : D/b ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : A.C * D + dK ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨κ,le_max_left _ _,?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with n hn h₁ h₂
  intro M hM
  change b * (n : ℝ)^dK / Real.log n ≤ ((P.T n).card : ℝ) at hn
  rw [← Fintype.card_coe] at hn
  have hl : 1 ≤ Real.log n := h₁
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast h₂.le
  have hm : 0 < (Fintype.card ↥(P.T n) : ℝ) := (by positivity :
    0 < b * (n : ℝ)^dK / Real.log n).trans_le hn
  constructor
  · calc
      _ = (D/b * Real.log n) * (b * (n : ℝ)^dK / Real.log n) := by field_simp
      _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_right hk (by positivity)).trans hM)
        hn (by positivity) (by have hk₁ : 1 ≤ κ := le_max_left _ _; exact
          (show 0 ≤ κ * Real.log n by positivity).trans hM)
  · have hj : Function.Injective (principalRow (P.T n)) :=
      fun i j h => Subtype.ext (P.inj n i.property j.property h)
    have hu (i) : (Ideal.absNorm (principalRow (P.T n) i) : ℝ) ≤ D * (n : ℝ)^dK :=
      (P.bounds n i.val i.property).2.2.trans
        (mul_le_mul_of_nonneg_right (by linarith : (5:ℝ)/4 ≤ D) (by positivity))
    have hc' := A.count _ hj _ (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ D by linarith) (one_le_pow₀ hp)) hu
    refine (Real.log_le_log hm hc').trans ?_
    rw [← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have ha := (Real.log_le_self (by positivity : 0 ≤ A.C*D)).trans
      (le_mul_of_one_le_right (by positivity) hl)
    refine le_trans (add_le_add ha le_rfl) ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans hM

end SarnakK.OrdinaryLaw
