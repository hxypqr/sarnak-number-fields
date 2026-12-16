module

public import SarnakK.RowSignEmpty

/-!
# A uniform logarithmic saving at all larger radii
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

theorem kai_saving {C : ℝ} (_hC : 0 < C) (m r : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
    r ≤ classScale R ∧ 0 < ⌊R⌋₊ ∧
      ((i:ℝ)*((m:ℝ)+1) ≤ Real.log (classScale R)^4) ∧
      C / Real.log (classScale R)^4 ≤ ((i:ℝ)⁻¹)^2 ∧
      C / Real.log (classScale R)^4 ≤ (i:ℝ)⁻¹ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun i : ℕ => (i:ℝ)*Real.log 2^4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (max ((m:ℝ)+1) C)),
    eventually_ge_atTop r,eventually_ge_atTop (1:ℕ)] with i h hr hi
  intro R hR
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hi₀ := zero_lt_one.trans_le hi'
  have hN : (2:ℝ)^i ≤ (classScale R:ℝ) :=
    (dyadic_floor_le hR).trans (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  have hR' : 0 < ⌊R⌋₊ :=
    Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) (dyadic_floor_le hR))
  have hiN : i ≤ classScale R := Nat.lt_two_pow_self.le.trans (by exact_mod_cast hN)
  have hh := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at hh
  have hp := pow_le_pow_left₀ (by positivity) hh 4
  rw [mul_pow] at hp
  have hm : (i:ℝ)*(m+1) ≤ Real.log (classScale R)^4 := by
    refine (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h) hi₀.le).trans ?_
    rw [← mul_assoc,← sq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi' (by decide : 2 ≤ 4))
      (by positivity)).trans hp
  have hpos : 0 < Real.log (classScale R)^4 := lt_of_lt_of_le (by positivity) hm
  have he : C / Real.log (classScale R)^4 ≤ ((i:ℝ)⁻¹)^2 := by
    rw [inv_pow,← one_div,div_le_div_iff₀ hpos (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h)
      (by positivity : (0:ℝ) ≤ i^2)).trans ?_
    rw [mul_right_comm,← pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi' (by decide : 3 ≤ 4))
      (by positivity)).trans hp
  refine ⟨hr.trans hiN,hR',hm,he,he.trans ?_⟩
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hi')

end SarnakK.PrimeClasses
