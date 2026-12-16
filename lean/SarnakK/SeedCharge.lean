module

public import SarnakK.SeedMessageCost

/-!
# Charging the rounded sample count to the initial entropy budget
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

/-- H is the number of sites. The allowance X absorbs the whole
fixed message, the cap, and the cost of rounding the sample size.
The term proportional to the expected sample size is charged at
the much smaller scale s. -/
theorem message_charge {Q X H M s C b : ℝ}
    (hX : 4 ≤ X) (hQ : X^8 ≤ Q) (hH : Q^2 ≤ H)
    (hM : 0 ≤ M) (hm : M ≤ X) (hs : 1 ≤ s) (hS : s ≤ X)
    (hc : C ≤ Q*X^4) (hb : b ≤ X) :
    (M * (1+C+b)) * s ≤ H/2 := by
  have hx : 1 ≤ X := by linarith
  have hq := (one_le_pow₀ hx (n:=8)).trans hQ
  have hx₀ := zero_le_one.trans hx
  have hq₀ := zero_le_one.trans hq
  have hu : X ≤ Q*X^4 := (show X ≤ X^4 by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ (4:ℕ) by decide)).trans
      (le_mul_of_one_le_left (by positivity) hq)
  calc
    _ ≤ (X * (3*(Q*X^4))) * X := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hc,hb,hu,hx] :
          1+C+b ≤ 3*(Q*X^4)) hM) (zero_le_one.trans hs))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hS
        (zero_le_one.trans hs) (by positivity)
    _ = Q * (6 * X^6) / 2 := by ring
    _ ≤ Q * X^8 / 2 := by
      have hx' : 6 ≤ X^2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_right hx' (show 0 ≤ X^6 by positivity)
      rw [← pow_add] at h6
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hq₀) (by norm_num)
    _ ≤ Q^2/2 := by
      rw [sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hq₀) (by norm_num)
    _ ≤ H/2 := by linarith

theorem sample_charge {H M S s L b : ℝ}
    (hs : 1 ≤ s) (_hb : 0 ≤ b)
    (hS : M*S = L/s^2) (hsmall : 4*L*b ≤ H*s) :
    (M * (2*S*b)) * s ≤ H/2 := by
  have hp : 0 < s := by linarith
  rw [show M*(2*S*b)*s = 2*(M*S)*b*s by ring,hS]
  field_simp
  linarith only [hsmall]

theorem rounded_charge {Q X H M s C S L b : ℝ}
    (hX : 4 ≤ X) (hQ : X^8 ≤ Q) (hH : Q^2 ≤ H)
    (hM : 0 ≤ M) (hm : M ≤ X) (hs : 1 ≤ s) (hS : s ≤ X)
    (hc : C ≤ Q*X^4) (hc₀ : 0 ≤ C) (hb : b ≤ X) (hb₀ : 0 ≤ b)
    (hS₀ : 0 ≤ S) (hsize : M*S = L/s^2) (hsmall : 4*L*b ≤ H*s) :
    M * max 1 (C + (⌈2*S⌉₊:ℝ)*b) ≤ H * Real.exp (-Real.log s) := by
  have hce := Nat.ceil_lt_add_one (show 0 ≤ 2*S by positivity)
  have hcost : max 1 (C + (⌈2*S⌉₊:ℝ)*b) ≤ 1+C+b+2*S*b := by
    apply max_le
    · linarith only [hc₀,hb₀,show 0 ≤ 2*S*b by positivity]
    · linarith only [mul_le_mul_of_nonneg_right hce.le hb₀]
  have hpos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rw [Real.exp_neg,Real.exp_log hpos,← div_eq_mul_inv,le_div_iff₀ hpos]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost hM) hpos.le)
  rw [mul_add,add_mul]
  linarith only [message_charge hX hQ hH hM hm hs hS hc hb,
    sample_charge hs hb₀ hsize hsmall]

end SarnakK.Seed
