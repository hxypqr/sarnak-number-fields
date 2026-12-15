module

public import SarnakK.AngularHeight
public import SarnakK.CompactDifference

/-!
# Decay from translation differences on the angular quotient

The first scale on which the character stays close to one provides
a translation at the preceding scale with a large multiplier.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField MeasureTheory SarnakK.CompactFourier

variable {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem angular_decay (F : C(AngQuot K, ℂ)) (k : ℕ) {L : ℝ} (hF : ‖F‖ ≤ L)
    (hd : ∀ n : ℕ, ∀ x ∈ angBall K n, ‖(difference x)^[k] F‖ ≤ L / (1 + (n : ℝ)) ^ k)
    (χ : AngQuot K →ₜ* Circle) :
    ‖CompactFourier.coeff μ F χ‖ ≤ 4 ^ k * L / (1 + (angHeight χ : ℝ)) ^ k := by
  have hL := (norm_nonneg F).trans hF
  by_cases h : angHeight χ = 0
  · rw [h,Nat.cast_zero,add_zero,one_pow,div_one]
    exact (coeff_norm_le μ F χ).trans (hF.trans (le_mul_of_one_le_left hL
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))))
  obtain ⟨x,hx,hχ⟩ := angHeight_near χ h
  refine (coeff_le_difference μ x F χ k hχ).trans
    ((mul_le_mul_of_nonneg_left (hd _ x hx) (by positivity)).trans ?_)
  have he : 1 + ((angHeight χ - 1 : ℕ) : ℝ) = (angHeight χ : ℝ) := by
    exact_mod_cast (by omega : 1 + (angHeight χ - 1) = angHeight χ)
  have hp : 1 ≤ (angHeight χ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [he,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = L * (2 * (1 + (angHeight χ : ℝ))) ^ k := by rw [mul_pow]; ring
    _ ≤ L * (4 * (angHeight χ : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hL
    _ = _ := by rw [mul_pow]; ring

end SarnakK.Hecke
