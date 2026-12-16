module

public import SarnakK.RaisingError
public import SarnakK.MarkedEndpoints

/-!
# Harmonic error estimates before and after lowering

A uniform rounding error is measured on the original window and on
each pulled window. No bound for the norm of the averaged push is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem testCross_cauchy {A B : Test}
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite)
    {a b : ℝ} (ha' : 0 ≤ a) (hb' : 0 ≤ b)
    (hA : testEnergy A ≤ a ^ 2) (hB : testEnergy B ≤ b ^ 2) :
    |testCross A B| ≤ a * b := by
  have h : discrim (testEnergy B) (-2 * testCross A B) (testEnergy A) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h0 := testEnergy_nonneg (A - t • B)
    rw [testEnergy_sub A B ha hb t] at h0
    linarith only [h0]
  unfold discrim at h
  apply le_of_sq_le_sq _ (mul_nonneg ha' hb')
  rw [sq_abs, mul_pow]
  linarith only [h, mul_le_mul hA hB (testEnergy_nonneg _) (sq_nonneg _)]

theorem testCross_sub_left (A B : Test) {C : Test}
    (hc : (Function.support C).Finite) :
    testCross (A - B) C = testCross A C - testCross B C := by
  have h (F : Test) : testCross F C =
      ∑ n ∈ hc.toFinset, ((F n).re * (C n).re + (F n).im * (C n).im) /
        (Ideal.absNorm (Ideal.span {n}) : ℝ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : C n = 0 := by
      by_contra hne
      exact hn (hc.mem_toFinset.mpr hne)
    simp [hz]
  rw [h, h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, div_eq_mul_inv]
  ring

theorem testEnergy_stability {A B : Test}
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite)
    {e G : ℝ} (he : 0 ≤ e) (hG : 0 ≤ G)
    (hA : testEnergy A ≤ G ^ 2) (hAB : testEnergy (A - B) ≤ e ^ 2) :
    |testEnergy A - testEnergy B| ≤ 2 * e * G + e ^ 2 := by
  have hx := testCross_cauchy (finite_test_sub A B ha hb) ha he hG hAB hA
  rw [testCross_sub_left A B ha, testCross_self, testCross_comm B A] at hx
  have h0 := testEnergy_nonneg (A - B)
  have h := testEnergy_sub A B ha hb 1
  rw [one_smul, mul_one, one_pow, one_mul] at h
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by linarith only [h, hAB, hl], by linarith only [h, h0, hu, sq_nonneg e]⟩

theorem testEnergy_window {F : Test} {S : Finset (𝓞 K)} {r M : ℝ}
    (hf : ∀ n ∉ S, F n = 0) (hr : ∀ n, ‖F n‖ ≤ r)
    (hm : harmonicMoment S (fun _ => 1) ≤ M ^ 2) :
    testEnergy F ≤ (r * M) ^ 2 := by
  rw [energy_on_support F S hf, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg r))
  unfold harmonicMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_one, one_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr n) 2) (norm_nonneg _)

theorem lower_sub_test (P : Finset (𝓞 K)) (A B : Test) :
    lower P (A - B) = lower P A - lower P B := by
  funext m
  simp only [lower, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sub_div, neg_sub, neg_sub_neg]

variable {P : Finset (𝓞 K)}
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))

include hne hp in
theorem energy_lower_of_pull {A : Test} (ha : (Function.support A).Finite) {G : ℝ}
    (h : ∀ p ∈ P, testEnergy (primePull p A) ≤ G) :
    testEnergy (lower P A) ≤ G := by
  refine (pull_energy_average hne hp A ha).trans ?_
  calc
    _ ≤ ∑ p ∈ P, primeWeight P p * G :=
      Finset.sum_le_sum fun p h' => mul_le_mul_of_nonneg_left (h p h') (primeWeight_nonneg P p)
    _ = _ := by rw [← Finset.sum_mul, primeWeight_sum hne hp, one_mul]

theorem pull_energy_window {A : Test} {S : Finset (𝓞 K)} {r M : ℝ}
    (hS : ∀ p ∈ P, ∀ n ∉ S, A (p * n) = 0) (hr : ∀ n, ‖A n‖ ≤ r)
    (hm : harmonicMoment S (fun _ => 1) ≤ M ^ 2) :
    ∀ p ∈ P, testEnergy (primePull p A) ≤ (r * M) ^ 2 := by
  intro p h
  exact testEnergy_window (fun n hn => by rw [primePull, hS p h n hn, neg_zero])
    (fun n => by rw [primePull, norm_neg]; exact hr _) hm

end SarnakK.PrimeTransfer
