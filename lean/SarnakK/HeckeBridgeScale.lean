module

public import SarnakK.HeckeBridgeSchedule
public import SarnakK.RaisingBridgeDyadic

/-!
# A prime exponent comparable to the double logarithm

The last exponent t is selected by the largest grid radius below X
on an arithmetic progression. The extra step in the spacing leaves
room for the factor t^16. This also proves the subpower constraint
for every fixed multiple of t.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem gridRadius_sq (i : ℕ) : (gridRadius K i)^2 ≤ gridRadius K (i+1) := by
  have hp : (2:ℝ) ≤ 2^(Module.finrank ℚ K+1) :=
    le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  rw [sq,gridRadius,← Real.exp_add,gridRadius,Real.exp_le_exp,pow_succ (2:ℕ) i,
    Nat.cast_mul,Nat.cast_ofNat,mul_pow,← mul_two]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem gridRadius_large : ∀ᶠ i : ℕ in atTop, (i:ℝ)^16 ≤ gridRadius K i := by
  filter_upwards [gridRadius_power K 16] with i hi
  exact (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr Nat.lt_two_pow_self.le) _).trans hi

theorem gridRadius_slack {D : ℕ} (hd : 1 ≤ D) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^16 * gridRadius K (D*t) ≤ gridRadius K ((D+1)*t) := by
  filter_upwards [gridRadius_large K,eventually_ge_atTop 1] with t ht ht'
  have hh := ht.trans (gridRadius_mono K (Nat.le_mul_of_pos_left t hd))
  have hp : 0 < gridRadius K (D*t) := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_right hh hp.le).trans ?_
  rw [← sq]
  exact (gridRadius_sq K _).trans (gridRadius_mono K (by rw [add_mul]; omega))

theorem last_grid (D : ℕ) (X : ℝ) :
    ∃ t : ℕ, X < gridRadius K ((D+1)*(t+1)) := by
  obtain ⟨n,hn⟩ := ((gridRadius_tendsto K).eventually (eventually_gt_atTop X)).exists
  exact ⟨n,hn.trans_le (gridRadius_mono K ((Nat.le_succ n).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))))⟩

def gridIndex (D : ℕ) (X : ℝ) : ℕ := Nat.find (last_grid K D X)

theorem gridIndex_upper (D : ℕ) (X : ℝ) :
    X < gridRadius K ((D+1)*(gridIndex K D X+1)) := Nat.find_spec (last_grid K D X)

theorem gridIndex_lower {D : ℕ} {X : ℝ} (hx : gridRadius K 0 ≤ X) :
    gridRadius K ((D+1)*gridIndex K D X) ≤ X := by
  by_cases h : gridIndex K D X = 0
  · simpa [h]
  have hl : gridIndex K D X - 1 < gridIndex K D X := Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide)
  have hn := not_lt.mp (Nat.find_min (last_grid K D X) hl)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at hn
  exact hn

theorem gridIndex_tendsto (D : ℕ) : Tendsto (gridIndex K D) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (gridRadius K ((D+1)*n))] with X hx
  by_contra! hn
  exact (gridIndex_upper K D X).not_ge
    ((gridRadius_mono K (Nat.mul_le_mul_left (D+1) hn)).trans hx)

theorem gridIndex_subpower {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (D B : ℕ) :
    Subpower (fun i => 2^(B*gridIndex K D (X i))) X := by
  intro k
  filter_upwards [((gridIndex_tendsto K D).comp hX).eventually (gridRadius_power K (B*k)),
    hX.eventually (eventually_ge_atTop (gridRadius K 0))] with i hi hx
  change ((2^(gridIndex K D (X i)):ℕ):ℝ)^(B*k) ≤ _ at hi
  rw [mul_comm B, pow_mul,Nat.cast_pow,← pow_mul]
  exact hi.trans ((gridRadius_mono K (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))).trans
    (gridIndex_lower K hx))

theorem gridRadius_log (n : ℕ) :
    Real.log (Real.log (gridRadius K n)) =
      ((Module.finrank ℚ K:ℝ)+1) * (n:ℝ) * Real.log 2 := by
  rw [gridRadius,Real.log_exp,Real.log_pow,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

variable {K} {D t : ℕ} {Y : ℝ}

theorem gridScale_log (hl : gridRadius K (D*t) ≤ Y)
    (hu : Y < gridRadius K ((D+1)*(t+1))) :
    ((Module.finrank ℚ K:ℝ)+1) * ((D*t:ℕ):ℝ) * Real.log 2 ≤ Real.log (Real.log Y) ∧
    Real.log (Real.log Y) <
      ((Module.finrank ℚ K:ℝ)+1) * (((D+1)*(t+1):ℕ):ℝ) * Real.log 2 := by
  have h₁ : 1 < gridRadius K (D*t) := Real.one_lt_exp_iff.mpr (by positivity)
  have hy := h₁.trans_le hl
  rw [← gridRadius_log K,← gridRadius_log K]
  exact ⟨Real.log_le_log (Real.log_pos h₁)
    (Real.log_le_log (zero_lt_one.trans h₁) hl),
    Real.log_lt_log (Real.log_pos hy) (Real.log_lt_log (zero_lt_one.trans hy) hu)⟩

end SarnakK.Hecke
