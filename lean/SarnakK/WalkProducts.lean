module

public import SarnakK.WalkLength

/-!
# Polynomial envelope for all products and errors along two walks
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators


theorem walk_saving (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, (Real.log X)^2 ≤ (k:ℝ) → X^j < (2:ℝ)^k := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2*(j:ℝ))),
    eventually_gt_atTop (1:ℝ)] with X h hX
  intro k hk
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  nlinarith only [hk,mul_lt_mul_of_pos_right h (Real.log_pos hX),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),
    Nat.cast_nonneg (α:=ℝ) k]

def walkPower (m B d : ℕ) : ℕ := m+1+(m+1)*(B*(d+1)*2)

theorem walk_products {Q X : ℝ} {ℓ m B d : ℕ}
    (hX : 1 ≤ X) (hq : 1 ≤ Q) (hQ : Q ≤ (Real.log X)^B)
    (hℓ : 0 < ℓ) (hw : (Real.log X)^ℓ ≤ X^(m+1)) :
    Q^(d+1) ≤ X^walkPower m B d ∧
      (Q^(d+1))^(ℓ+ℓ) ≤ X^walkPower m B d := by
  suffices ht : (Q^(d+1))^(ℓ+ℓ) ≤ X^walkPower m B d from
    ⟨(le_self_pow₀ (one_le_pow₀ hq) (by omega : ℓ+ℓ ≠ 0)).trans ht,ht⟩
  have hl := Real.log_nonneg hX
  calc
    _ ≤ (((Real.log X)^B)^(d+1))^(ℓ+ℓ) :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hQ _) _
    _ = ((Real.log X)^ℓ)^(B*(d+1)*2) := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      congr 1
      ring
    _ ≤ (X^(m+1))^(B*(d+1)*2) := pow_le_pow_left₀ (by positivity) hw _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX (Nat.le_add_left _ _)

theorem walk_room :
    ∀ᶠ X : ℝ in atTop, ∀ ℓ : ℕ, (ℓ:ℝ) ≤ (Real.log X)^2 → ((ℓ+ℓ:ℕ):ℝ) ≤ X := by
  filter_upwards [log_room 2 2,eventually_gt_atTop (1:ℝ)] with X hx hX
  intro ℓ hℓ
  have hpos := Real.log_pos hX
  have h := (le_div_iff₀ (by positivity : 0 < (Real.log X)^2)).mp
    (hx _ (by positivity) le_rfl)
  rw [Nat.cast_add]
  linarith only [h,hℓ]

end SarnakK.SimLift
