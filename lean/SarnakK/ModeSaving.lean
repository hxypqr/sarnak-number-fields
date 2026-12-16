module

public import SarnakK.ModeBudget

/-!
# A power saving uniform in polynomially bounded conductor and height

For sufficiently large X each of the three logarithms costs at most
X^(1/200). After normalization the exponent is 177/200 + 3/200 - 1.
The threshold is independent of B and T₀.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter

theorem mode_saving {A U C C₀ L R : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (hR : 0 < R) (m : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ X : ℝ in atTop, ∀ B T₀ : ℝ,
      1 ≤ B → 1 ≤ T₀ → B * T₀ ≤ X ^ m →
      (Real.log X / X) * modeBudget A U (3/4) B T₀ C X R L C₀ ≤
        C' * X ^ (-(1/10) : ℝ) := by
  let D := 180000 * (C + U + 1) * 7 + 10
  have hD : 0 ≤ D := by unfold D; positivity
  let Z := 2 * C₀ * (L * (D * (1 + (m : ℝ) ^ 2)) / 2 + A * (L * R ^ (3/4 : ℝ)))
  refine ⟨Z, by unfold Z; positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).def
    (show (0 : ℝ) < 1 from zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with X hX hlogX
  intro B T₀ hB hT₀ hb
  have hx : 0 < X := zero_lt_one.trans_le hX
  let t := X ^ (1/200 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hX (by norm_num)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hl : Real.log X ≤ t := by
    change ‖Real.log X‖ ≤ 1 * ‖t‖ at hlogX
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX),
      abs_of_pos ht₀] using hlogX
  have hp : 1 ≤ B * T₀ := one_le_mul_of_one_le_of_one_le hB hT₀
  have hm : Real.log (B * T₀) ≤ (m : ℝ) * t := by
    have h := Real.log_le_log (zero_lt_one.trans_le hp) hb
    rw [Real.log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have hq : 1 + Real.log (B * T₀) ^ 2 ≤ (1 + (m : ℝ) ^ 2) * t ^ 2 := by
    rw [add_mul, one_mul, ← mul_pow]
    exact add_le_add (one_le_pow₀ ht) (pow_le_pow_left₀ (Real.log_nonneg hp) hm 2)
  have hr : (R * X) ^ (3/4 : ℝ) ≤ R ^ (3/4 : ℝ) * (t ^ 2 * X ^ sigma₀) := by
    rw [Real.mul_rpow hR.le hx.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le hX (show (3/4 : ℝ) ≤ sigma₀ by norm_num [sigma₀])).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
  have hb' : modeBudget A U (3/4) B T₀ C X R L C₀ ≤ Z * (t ^ 2 * X ^ sigma₀) := by
    calc
      _ ≤ 2 * C₀ * (L * (D * ((1 + (m : ℝ) ^ 2) * t ^ 2)) * X ^ sigma₀ / 2 +
          A * (L * (R ^ (3/4 : ℝ) * (t ^ 2 * X ^ sigma₀)))) := by
        unfold modeBudget
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hD) hL) (by positivity))
            (by norm_num)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hL) hA
      _ = _ := by unfold Z; ring
  have ht' : t ^ 3 * X ^ sigma₀ / X = X ^ (-(1/10) : ℝ) := by
    unfold t
    have he : (1/200 : ℝ) * ((3 : ℕ) : ℝ) + sigma₀ - 1 = -(1/10) := by norm_num [sigma₀]
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_sub_one hx.ne', he]
  calc
    _ ≤ (t / X) * (Z * (t ^ 2 * X ^ sigma₀)) :=
      mul_le_mul (div_le_div_of_nonneg_right hl hx.le) hb'
        (by unfold modeBudget; positivity) (by positivity)
    _ = Z * (t ^ 3 * X ^ sigma₀ / X) := by ring
    _ = _ := by rw [ht']

end SarnakK.Hecke
