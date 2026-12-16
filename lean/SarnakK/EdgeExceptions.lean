module

public import SarnakK.EdgePointwise
public import SarnakK.EdgeWeights

/-!
# Paying for nonunit labels and the frequency tail on the same scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

open Filter

theorem edge_exception {d : ℕ} (hd : 0 < d) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, (Real.log X)^32 ≤ (Q:ℝ) → (Q:ℝ) ≤ X →
      ∀ b : ℕ, 0 < b → (b:ℝ) ≤ X^j →
      (b.primeFactors.card:ℝ)*d*edgeCap d Q ≤ primeError Q := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let T := 2*(d:ℝ)^2*j/Real.log 2
  have hT : 0 ≤ T := by unfold T; positivity
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400)).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop T),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hX hF
  intro Q hQ hq b hb hb'
  have h₀ := (le_self_pow₀ hF (by decide : (32:ℕ) ≠ 0)).trans hQ
  have h₁ := hF.trans h₀
  have hY := le_self_pow₀ h₁ hd.ne'
  have hD := le_trans hX (Real.rpow_le_rpow (zero_le_one.trans hF) h₀
    (by norm_num : (0:ℝ) ≤ 1/400))
  have hlog := Real.log_le_log (zero_lt_one.trans_le h₁) hq
  have hf := SimLift.factor_count hb hb'
  rw [Real.log_pow] at hf
  have hl : (b.primeFactors.card:ℝ)*d*(2 * Real.log ((Q:ℝ)^d)) ≤ T*(Real.log X)^2 := by
    rw [Real.log_pow]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg d))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg d)) (by norm_num))
      (by have := Real.log_nonneg h₁; positivity) (by positivity)) ?_
    unfold T
    exact le_of_eq (by ring)
  unfold edgeCap primeError
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
    (price_absorb h₁ hF hY hD hQ)
  exact hl.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (h₁.trans hY) (by norm_num [sigma₀])))

theorem edge_tail {d : ℕ} {A X r T m : ℝ} {Q : ℕ}
    (hA : 0 ≤ A) (hm : 0 ≤ m) (hm' : m ≤ T)
    (hX : 1 ≤ X) (hX' : 8*A*T ≤ X) (hr : (X^2)⁻¹ ≤ r)
    (hQ : 1 ≤ (Q:ℝ)) (hq : (Q:ℝ) ≤ X) :
    8*(X^(2*(d+1)+2))⁻¹*A*(r⁻¹)^(d+1)*m ≤ primeError Q := by
  have hp := zero_lt_one.trans_le hX
  have hh : r⁻¹ ≤ X^2 := (inv_anti₀ (by positivity) hr).trans_eq (inv_inv _)
  have hr' := (by positivity : 0 < (X^2)⁻¹).trans_le hr
  calc
    _ ≤ 8*(X^(2*(d+1)+2))⁻¹*A*(X^2)^(d+1)*T := by gcongr
    _ = (8*A*T)/(X^2) := by rw [pow_add,pow_mul]; field_simp
    _ ≤ X/(X^2) := div_le_div_of_nonneg_right hX' (by positivity)
    _ = X^(-(1:ℝ)) := by rw [Real.rpow_neg_one];field_simp
    _ ≤ (Q:ℝ)^(-(1:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hQ) hq (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)

end SarnakK.PrimeTransfer.ArchPeriod
