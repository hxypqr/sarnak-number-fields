module

public import SarnakK.MellinDecay
public import SarnakK.HeckeDecay

/-! # Mellin decay of arbitrary order on the shifted strip -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex Set
open scoped ContDiff

def highMellinCost (N : ℕ) (f : ℝ → ℂ) :=
  3^(N+2) * stripMass (radial^[N+2] f)

theorem highMellinCost_nonneg (N : ℕ) (f : ℝ → ℂ) : 0 ≤ highMellinCost N f :=
  mul_nonneg (by positivity) (stripMass_nonneg _)

theorem mellin_power {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (N : ℕ) (z : ℂ) (hz : z.re ∈ Icc (15/16) 2) :
    ‖mellin f z‖ * (1 + |z.im|)^N * (1 + z.im^2) ≤ highMellinCost N f := by
  have hσ : z.re ∈ Icc sigma₀ 2 :=
    ⟨le_trans (by norm_num [sigma₀]) hz.1,hz.2⟩
  have hn : z ≠ 0 := fun he => by have := hz.1; rw [he,zero_re] at this; norm_num at this
  obtain ⟨hd,hs',he⟩ := mellin_iterate hr hf hs (N+2)
  have hm := mellin_strip hr hd.continuous hs' hσ
  rw [he _ hn,norm_mul,norm_pow,norm_neg] at hm
  have hy : 1 + |z.im| ≤ 3 * ‖z‖ := by
    linarith [abs_im_le_norm z,abs_re_le_norm z,le_abs_self z.re,hz.1]
  have hq : 1 + z.im^2 ≤ (1 + |z.im|)^2 := by
    nlinarith [sq_abs z.im,abs_nonneg z.im]
  rw [mul_assoc]
  calc
    _ ≤ ‖mellin f z‖ * ((1 + |z.im|)^N * (1 + |z.im|)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (norm_nonneg _)
    _ ≤ ‖mellin f z‖ * (3 * ‖z‖)^(N+2) := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy _) (norm_nonneg _)
    _ = 3^(N+2) * (‖z‖^(N+2) * ‖mellin f z‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

theorem mellin_vertical_two {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) :
    Complex.VerticalIntegrable (mellin f) 2 := by
  refine (integrable_vertical (g := mellin f) (a := 2) (C := highMellinCost 0 f)
    (fun z _ => (mellin_positive_support hr hf.continuous hs z).2.continuousAt) ?_).1
  intro y
  let z : ℂ := ((2 : ℝ) : ℂ) + y * I
  have hre : z.re = 2 := by simp [z]
  have him : z.im = y := by simp [z]
  have h := mellin_power hr hf hs 0 z (by rw [hre]; norm_num)
  rw [him,pow_zero,mul_one] at h
  change ‖mellin f z‖ ≤ _
  rwa [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)]

end SarnakK.Hecke
