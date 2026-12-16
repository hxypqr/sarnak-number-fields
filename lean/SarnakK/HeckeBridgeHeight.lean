module

public import SarnakK.HeckeBridgeProfiles

/-!
# Heights in a string of changes of length

It suffices to control the last prime scale at the initial centre.
The fourth moment and every lower annulus then fit simultaneously.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer

variable (K : Type) [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem normCeiling_pow (D u : ℕ) (hu : 0 < u) :
    normCeiling K (D*u) ≤ ((2^u : ℕ) : ℝ)^(D*dK+1) := by
  unfold normCeiling
  rw [mul_comm D u, pow_mul, Nat.cast_pow, pow_succ', pow_mul]
  refine mul_le_mul ?_ le_rfl (by positivity) (by positivity)
  have h : (2 : ℝ) ≤ ((2^u : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ (2:ℕ)^u by
      simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ u from hu))
  exact (by norm_num : (5:ℝ)/4 ≤ 2).trans h

theorem normCeiling_height (D u : ℕ) (hu : 0 < u) {X : ℝ}
    (hx : ((2^u : ℕ) : ℝ)^((D*dK+1)*4+1) ≤ X) :
    normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) := by
  have h := pow_le_pow_left₀ (zero_le_one.trans (one_le_normCeiling K (D*u)))
    (normCeiling_pow K D u hu) 4
  rw [le_div_iff₀ (by positivity : 0 < ((2^u : ℕ) : ℝ))]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2^u : ℕ) : ℝ))).trans ?_
  rw [← pow_mul,← pow_succ]
  exact hx

theorem subpower_height {u : ℕ → ℕ} {X : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hs : Subpower (fun j => 2 ^ u j) X)
    (D : ℕ) (Y : ℝ) :
    ∀ᶠ j in atTop, Y ≤ X j / ((2^(u j) : ℕ) : ℝ) ∧
      normCeiling K (D*u j)^4 ≤ X j / ((2^(u j) : ℕ) : ℝ) := by
  have h := (subpower_div_dyadic
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hu) hs).1
  filter_upwards [h.eventually (eventually_ge_atTop Y),hu.eventually (eventually_gt_atTop 0),
    hs ((D*dK+1)*4+1)] with j hy hj hx
  exact ⟨hy,normCeiling_height K D _ hj hx⟩

end SarnakK.Hecke
