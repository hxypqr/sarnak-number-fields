module

public import SarnakK.HarmonicMarkTransfer

/-!
# Harmonic second moments of lowered tests

Cauchy–Schwarz turns a positive transferred correlation into a lower
bound for the second moment of the lowered test. The estimate works
on any finite set, including the preimage set or a covering annulus.
The centered version uses the same mean square error as the prime mark
estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem harmonic_sq_le (S : Finset (𝓞 K)) (f g : 𝓞 K → ℂ) :
    ‖harmonic S f g‖ ^ 2 ≤ harmonicMoment S f * harmonicMoment S g := by
  let v (u : 𝓞 K → ℂ) (n : 𝓞 K) := ‖u n‖ / Real.sqrt ‖normN n‖
  have hv (u : 𝓞 K → ℂ) : ∑ n ∈ S, v u n ^ 2 = harmonicMoment S u := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold v
    rw [div_pow, Real.sq_sqrt (norm_nonneg _)]
  have h : ‖harmonic S f g‖ ≤ ∑ n ∈ S, v f n * v g n := by
    unfold harmonic
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro n _
    unfold v
    rw [norm_div, norm_mul, div_mul_div_comm, ← sq, Real.sq_sqrt (norm_nonneg _)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq S (v f) (v g)
  rw [hv, hv] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hs

private theorem level_zero_moment (P S : Finset (𝓞 K)) (W : 𝓞 K → ℂ) :
    harmonicMoment S (level P W 0) ≤ harmonicMoment S W := by
  unfold harmonicMoment
  refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
  rw [level, orderedMass, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)

theorem lower_moment_bound (P Q S : Finset (𝓞 K)) (F : 𝓞 K → ℂ) {v B : ℝ}
    (hv : 0 < v) (hB : 0 < B) (hmass : harmonicMoment S (orderedMass Q 1) ≤ B)
    (hcorr : v ≤ (harmonic S (level P (orderedMass Q 1) 0) (lower P F)).re) :
    v ^ 2 / B ≤ harmonicMoment S (lower P F) := by
  have h := hcorr.trans (Complex.re_le_norm _)
  have hnonneg : 0 ≤ harmonicMoment S (lower P F) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [div_le_iff₀ hB, mul_comm _ B]
  exact ((pow_le_pow_left₀ hv.le h 2).trans (harmonic_sq_le S _ _)).trans
    (mul_le_mul_of_nonneg_right ((level_zero_moment P S _).trans hmass) hnonneg)

theorem harmonicMoment_centered_le (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ) :
    harmonicMoment S f ≤ 2 * (harmonicMoment S (fun _ => 1) +
      harmonicMoment S (fun n => f n - 1)) := by
  unfold harmonicMoment
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hn : ‖f n‖ ≤ ‖f n - 1‖ + ‖(1 : ℂ)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f n - 1) (1 : ℂ)
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  nlinarith only [sq_nonneg (‖f n - 1‖ - ‖(1 : ℂ)‖)]

theorem lower_moment_centered (P Q S : Finset (𝓞 K)) (F : 𝓞 K → ℂ) {v B : ℝ}
    (hv : 0 < v) (hB : 0 < B) (hone : harmonicMoment S (fun _ => 1) ≤ B ^ 2)
    (herr : harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ (1 : ℝ) ^ 2)
    (hcorr : v ≤ (harmonic S (level P (orderedMass Q 1) 0) (lower P F)).re) :
    v ^ 2 / (2 * (B ^ 2 + 1)) ≤ harmonicMoment S (lower P F) := by
  have hb : 0 < 2 * (B ^ 2 + 1) := mul_pos (by norm_num) (add_pos (pow_pos hB 2) zero_lt_one)
  refine lower_moment_bound P Q S F hv hb ?_ hcorr
  rw [one_pow] at herr
  exact (harmonicMoment_centered_le S _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hone herr) (by norm_num))

end SarnakK.PrimeTransfer
