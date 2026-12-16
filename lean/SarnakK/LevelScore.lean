module

public import SarnakK.ScoreFactor
public import SarnakK.TestEnergy

/-!
# Exact changes of the normalized arithmetic score

All support conditions concern individual tests. In particular a subtraction
may enlarge the support. The formula for each admissible direction holds
before making any approximation by a test at the next level.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def levelScore (P Q : Finset (𝓞 K)) (t q : ℝ) (j : ℕ) (A : Test) : ℝ :=
  totalPair P Q j A / divisor t q j

omit [NumberField K] in
theorem finite_test_scale (A : Test) (h : (Function.support A).Finite) (r : ℝ) :
    (Function.support (r • A)).Finite := by
  apply h.subset
  intro x hx
  change (r • A) x ≠ 0 at hx
  exact fun hz => hx (by rw [Pi.smul_apply, show A x = 0 from hz, smul_zero])

omit [NumberField K] in
theorem finite_test_sub (A B : Test) (ha : (Function.support A).Finite)
    (hb : (Function.support B).Finite) : (Function.support (A - B)).Finite := by
  apply (ha.union hb).subset
  intro x hx
  change (A - B) x ≠ 0 at hx
  by_contra h
  have h₁ : A x = 0 := Classical.byContradiction fun he => h (Or.inl he)
  have h₂ : B x = 0 := Classical.byContradiction fun he => h (Or.inr he)
  exact hx (by rw [Pi.sub_apply, h₁, h₂, sub_zero])

theorem energy_rescale (A : Test) {r : ℝ} (hr : 0 < r) (h : testEnergy A ≤ r ^ 2) :
    testEnergy (r⁻¹ • A) ≤ 1 := by
  rw [testEnergy_scale, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_one]
  exact h

theorem levelScore_sub (P Q : Finset (𝓞 K)) (t q : ℝ) (j : ℕ) (A B : Test)
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite) (r : ℝ) :
    levelScore P Q t q j (r⁻¹ • (A - t • B)) =
      (levelScore P Q t q j A - t * levelScore P Q t q j B) / r := by
  unfold levelScore
  rw [totalPair_scale, totalPair_sub P Q j A _ ha (finite_test_scale B hb t),
    totalPair_scale]
  simp only [div_eq_mul_inv]
  ring

variable (P Q : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})

include hp hq hd in
theorem levelScore_lower {t q : ℝ} (ht : t ≤ 1 / 8) (hpos : 0 < q) {j : ℕ}
    (hj : 0 < j) (A : Test) (ha : (Function.support A).Finite) (r : ℝ) :
    levelScore P Q t q (j-1) (r⁻¹ • lower P A) =
      ratio t q j * levelScore P Q t q j A / r := by
  have hv : 0 < 1 - 2 * t := by linarith
  have hg : 0 < ratio t q j := mul_pos hpos (pow_pos hv _)
  unfold levelScore
  rw [totalPair_scale, ← totalPair_lower P Q hp hq hd (j-1) A ha, Nat.sub_add_cancel hj,
    ← divisor_pred_mul_ratio (t := t) (q := q) hj]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ratio t q j * (ratio t q j)⁻¹ *
        (r⁻¹ * totalPair P Q j A * (divisor t q (j-1))⁻¹) := by rw [mul_inv_cancel₀ hg.ne', one_mul]
    _ = _ := by ring

include hp hq hd in
theorem levelScore_raise (t q : ℝ) {j : ℕ} (hj : 0 < j) (C : Test)
    (hc : (Function.support C).Finite) (r : ℝ) :
    levelScore P Q t q (j+1) (r⁻¹ • C) =
      levelScore P Q t q j (lower P C) / (r * ((1 - 2*t) * ratio t q j)) := by
  unfold levelScore
  rw [totalPair_scale, totalPair_lower P Q hp hq hd j C hc, divisor_succ, ratio_succ hj]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SarnakK.PrimeTransfer
