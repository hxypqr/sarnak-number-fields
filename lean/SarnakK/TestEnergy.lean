module

public import SarnakK.TotalPair

/-!
# Harmonic energy of complex tests

The real cross term pairs the real and imaginary coordinates separately.
Division by the norm of the zero ideal contributes zero, so the formulas
also hold for tests whose support contains the origin.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

/-- Squared norm with the reciprocal ideal norm as weight. -/
def testEnergy (A : 𝓞 K → ℂ) : ℝ :=
  ∑' n, ‖A n‖ ^ 2 / (Ideal.absNorm (Ideal.span {n}) : ℝ)

/-- Real inner product of the two complex values with the same weight. -/
def testCross (A B : 𝓞 K → ℂ) : ℝ :=
  ∑' n, ((A n).re * (B n).re + (A n).im * (B n).im) /
    (Ideal.absNorm (Ideal.span {n}) : ℝ)

theorem testEnergy_nonneg (A : 𝓞 K → ℂ) : 0 ≤ testEnergy A := by
  unfold testEnergy
  exact tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem testEnergy_scale (A : 𝓞 K → ℂ) (r : ℝ) :
    testEnergy (r • A) = r ^ 2 * testEnergy A := by
  simp only [testEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_div_assoc, tsum_mul_left]

private theorem testEnergy_sum (A : 𝓞 K → ℂ) (S : Finset (𝓞 K))
    (ha : ∀ n ∉ S, A n = 0) :
    testEnergy A = ∑ n ∈ S, ‖A n‖ ^ 2 / (Ideal.absNorm (Ideal.span {n}) : ℝ) := by
  unfold testEnergy
  refine tsum_eq_sum fun n hn => ?_
  simp [ha n hn]

private theorem testCross_sum (A B : 𝓞 K → ℂ) (S : Finset (𝓞 K))
    (ha : ∀ n ∉ S, A n = 0) :
    testCross A B = ∑ n ∈ S, ((A n).re * (B n).re + (A n).im * (B n).im) /
      (Ideal.absNorm (Ideal.span {n}) : ℝ) := by
  unfold testCross
  refine tsum_eq_sum fun n hn => ?_
  simp [ha n hn]

private theorem energy_sub_term (x y : ℂ) (t w : ℝ) :
    ‖x - t • y‖ ^ 2 / w = ‖x‖ ^ 2 / w -
      2 * t * ((x.re * y.re + x.im * y.im) / w) + t ^ 2 * (‖y‖ ^ 2 / w) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Expand all three terms on a common finite set before splitting the sum. -/
theorem testEnergy_sub (A B : 𝓞 K → ℂ)
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite) (t : ℝ) :
    testEnergy (A - t • B) = testEnergy A - 2 * t * testCross A B + t ^ 2 * testEnergy B := by
  let S := (ha.union hb).toFinset
  have hout (n : 𝓞 K) (hn : n ∉ S) : A n = 0 ∧ B n = 0 := by
    constructor
    · by_contra h
      exact hn ((ha.union hb).mem_toFinset.mpr (Or.inl h))
    · by_contra h
      exact hn ((ha.union hb).mem_toFinset.mpr (Or.inr h))
  rw [testEnergy_sum (A - t • B) S (fun n h => by
        simp only [Pi.sub_apply, Pi.smul_apply, (hout n h).1, (hout n h).2, smul_zero, sub_zero]),
      testEnergy_sum A S (fun n h => (hout n h).1),
      testCross_sum A B S (fun n h => (hout n h).1),
      testEnergy_sum B S (fun n h => (hout n h).2)]
  simp only [Pi.sub_apply, Pi.smul_apply, energy_sub_term, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem testCross_le (A B : 𝓞 K → ℂ)
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite) :
    2 * testCross A B ≤ testEnergy A + testEnergy B := by
  have h := testEnergy_nonneg (A - (1 : ℝ) • B)
  rw [testEnergy_sub A B ha hb, mul_one, one_pow, one_mul] at h
  linarith

end SarnakK.PrimeTransfer
