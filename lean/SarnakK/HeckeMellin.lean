module

public import SarnakK.HeckePrimeIntegral
public import SarnakK.HeckeShiftBound

/-! # Mellin inversion of a smoothed prime-ideal-power sum -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Complex

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

private theorem scale_kernel {X : ℝ} (hX : 0 < X) (w : ℂ → ℂ) (z c d : ℂ) (n : ℕ) :
    scaleWeight X w z * (c * (d * (n : ℂ) ^ (-z))) =
      (c * d) * (((((n : ℝ) / X : ℝ) : ℂ) ^ (-z)) • w z) := by
  rw [scaleWeight, smul_eq_mul, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hX.le, Complex.ofReal_natCast,
    Complex.cpow_neg (X : ℂ), div_inv_eq_mul]
  ring

theorem Regularized.mellin_primes (D : Regularized χ) {a X : ℝ} (ha : 1 < a) (hX : 0 < X)
    (f : ℝ → ℂ) (hf : MellinConvergent f (a : ℂ))
    (hm : Complex.VerticalIntegrable (mellin f) a) (hc : ∀ x : ℝ, 0 < x → ContinuousAt f x) :
    HasSum (fun q : PrimeIndex K =>
        (powerLog q : ℂ) * coeff χ (powerIdeal q) * f ((Ideal.absNorm (powerIdeal q) : ℝ) / X))
      ((1 / (2 * Real.pi) : ℝ) • ∫ y, vertical
        (fun z => scaleWeight X (mellin f) z * (-logDeriv D.f z)) a y) := by
  let s := fun y : ℝ => (a : ℂ) + y * I
  have hs : Continuous s := by unfold s; fun_prop
  have hre (y : ℝ) : (s y).re = a := by simp [s]
  have hi : Integrable (fun y => mellin f (s y)) := hm
  have hw : Integrable (fun y => scaleWeight X (mellin f) (s y)) := by
    refine hi.bdd_mul (f := fun y => (X : ℂ) ^ (s y)) (c := X ^ a)
      (hs.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hre y]
  have h := D.integral_prime_series s hs (by rw [hre]; exact ha)
    (fun y => (hre y).trans (hre 0).symm) (fun y => scaleWeight X (mellin f) (s y)) hw
  refine (h.const_smul (1 / (2 * Real.pi) : ℝ)).congr_fun ?_
  intro q
  have hx := div_pos (Nat.cast_pos.mpr (powerNorm_pos q) : (0 : ℝ) < _) hX
  rw [← mellinInv_mellin_eq a f hx hf hm (hc _ hx)]
  simp_rw [powerTerm, idealTerm, scale_kernel hX, integral_const_mul]
  rw [mellinInv, mul_smul_comm]

end SarnakK.Hecke
