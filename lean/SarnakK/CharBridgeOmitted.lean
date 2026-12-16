module

public import SarnakK.CharBridgeRayMode
public import SarnakK.IdealDivisorLog
public import SarnakK.CharBridgePolar

/-! # Counting omitted prime ideals through the prime-power divisor identity -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open IsDedekindDomain NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {I : Type} {b : ℕ}

theorem principal_modulus_divisor (p : PrimeElement K)
    (hn : ¬ IsUnit (reduceLabel K b p.val)) :
    (primePlace p).asIdeal ∣ Ideal.span ({(b:𝓞 K)} : Set (𝓞 K)) := by
  obtain ⟨hp,hm⟩ := rationalBelow_spec p.property
  have hd : rationalBelow p.val ∣ b := by
    by_contra h
    exact hn (prime_residue_unit p.property (hp.coprime_iff_not_dvd.mpr h))
  have hdiv : p.val ∣ (b : 𝓞 K) :=
    dvd_trans (Ideal.mem_span_singleton.mp hm) (map_dvd (Nat.castRingHom (𝓞 K)) hd)
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr hdiv))

theorem classTest_bound (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ)
    (p : HeightOneSpectrum (𝓞 K)) :
    ‖classTest χ 1 f X p‖ ≤
      Real.log (Ideal.absNorm p.asIdeal:ℝ) * ‖f ((Ideal.absNorm p.asIdeal:ℝ) / X)‖ := by
  have hN : 1 ≤ (Ideal.absNorm p.asIdeal:ℝ) := Nat.one_le_cast.mpr
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot))
  have hlog := Real.log_nonneg hN
  have hχ : ‖primeValue χ p‖ ≤ 1 := by unfold primeValue; split <;> simp
  unfold classTest
  split
  · rw [primeTest,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hlog hχ) (norm_nonneg _)
  · rw [norm_zero]
    positivity

theorem classTest_majorant (χ : I → HeckeCharacter K) (f : I → ℝ → ℂ)
    {X L : ℝ} (hX : 0 < X)
    (hb : ∀ y : ℝ, 0 < y → Summable (fun i => ‖f i y‖) ∧ (∑' i, ‖f i y‖) ≤ L)
    (p : HeightOneSpectrum (𝓞 K)) :
    Summable (fun i => classTest (χ i) 1 (f i) X p) ∧
      ‖∑' i, classTest (χ i) 1 (f i) X p‖ ≤ L * Real.log (Ideal.absNorm p.asIdeal:ℝ) := by
  have hN : 1 ≤ (Ideal.absNorm p.asIdeal:ℝ) := Nat.one_le_cast.mpr
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot))
  have hlog := Real.log_nonneg hN
  obtain ⟨hs,he⟩ := hb _ (div_pos (zero_lt_one.trans_le hN) hX)
  have hsum := hs.mul_left (Real.log (Ideal.absNorm p.asIdeal:ℝ))
  have h := fun i => classTest_bound (χ i) (f i) X p
  have hi := Summable.of_norm_bounded hsum h
  refine ⟨hi,(norm_tsum_le_tsum_norm hi.norm).trans
    ((Summable.tsum_le_tsum h hi.norm hsum).trans ?_)⟩
  rw [tsum_mul_left,mul_comm L]
  exact mul_le_mul_of_nonneg_left he hlog

end SarnakK.Hecke