module

public import SarnakK.RowSignClean
public import SarnakK.RaisingBridgeMarkRoom

/-!
# A short terminal walk whose number of label choices beats any fixed power
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators


/-- Choose the first power of log X above X^m. This keeps every
fixed power of log X polynomial in X after a whole walk. -/
theorem walk_length {X : ℝ} (m : ℕ) (h : 2 ≤ Real.log X) (hX : 1 ≤ X)
    (hm : 2*m+1 ≤ Real.log X) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ:ℝ) ≤ (Real.log X)^2 ∧
      X^m < (Real.log X)^ℓ ∧ (Real.log X)^ℓ ≤ X^(m+1) := by
  have h₁ : 1 < Real.log X := by linarith
  have hs := pow_unbounded_of_one_lt (X^m) h₁
  let n := Nat.find hs
  have hi : X^m < (Real.log X)^n := Nat.find_spec hs
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he,pow_zero] at hi
    exact hi.not_ge (one_le_pow₀ hX)
  have hp : (Real.log X)^(n-1) ≤ X^m :=
    le_of_not_gt (Nat.find_min hs (show n-1 < n by omega))
  refine ⟨n,hn,?_,hi,?_⟩
  · have hc : (2:ℝ)^(n-1) ≤ X^m := (pow_le_pow_left₀ (by norm_num) h _).trans hp
    have hh := Real.log_le_log (by positivity) hc
    rw [Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
    have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h₂ := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] :
      1/2 ≤ Real.log 2) (sub_nonneg.mpr hx)
    nlinarith only [h₂,hh,mul_le_mul_of_nonneg_right hm (zero_le_one.trans h₁.le),h]
  · conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [pow_succ,pow_succ]
    exact mul_le_mul hp ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hX)).trans
      (by linarith)) (by linarith) (by positivity)

theorem walk_lengths (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ:ℝ) ≤ (Real.log X)^2 ∧
      X^m < (Real.log X)^ℓ ∧ (Real.log X)^ℓ ≤ X^(m+1) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*(m:ℝ)+1))] with X h hX hm
  exact walk_length m h hX hm

end SarnakK.SimLift
