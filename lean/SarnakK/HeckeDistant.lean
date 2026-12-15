module

public import SarnakK.HeckeHigher

/-! # One distant line with a uniform lower bound for all characters -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem coeff_top (χ : HeckeCharacter K) : coeff χ ⊤ = 1 := by
  rw [← Ideal.one_eq_top]
  rw [coeff, ite_eq_right (show (1 : Ideal (𝓞 K)) ≠ ⊥ from one_ne_zero),
    normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]

theorem coeff_le_trivial (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) :
    ‖coeff χ J‖ ≤ ‖coeff (1 : HeckeCharacter K) J‖ := by
  refine induction_on_prime J ?_ ?_ ?_
  · change ‖coeff χ ⊥‖ ≤ ‖coeff (1 : HeckeCharacter K) ⊥‖
    simp [coeff]
  · intro u hu
    obtain rfl : u = ⊤ := by simpa using hu
    simp only [coeff_top, le_refl]
  · intro L p _ hp ih
    let q : HeightOneSpectrum (𝓞 K) := ⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
    have h : ‖coeff χ p‖ ≤ ‖coeff (1 : HeckeCharacter K) p‖ := by
      simpa only [powerIdeal, q, zero_add, pow_one] using coeff_dom χ q 0 0
    rw [coeff_mul,coeff_mul,norm_mul,norm_mul]
    exact mul_le_mul h ih (norm_nonneg _) (norm_nonneg _)

private theorem distant_term (χ : HeckeCharacter K) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.re = 2+t) (J : Ideal (𝓞 K)) :
    ‖idealTerm χ z J - (if J = ⊤ then 1 else 0)‖ ≤
      ‖idealTerm (1 : HeckeCharacter K) 2 J‖ * (2 : ℝ)^(-t) := by
  by_cases hu : J = ⊤
  · subst J
    simp only [idealTerm,coeff_top,Ideal.absNorm_top,Nat.cast_one,
      Complex.one_cpow,ite_true,mul_one,sub_self,norm_zero]
    positivity
  rw [ite_eq_right hu,sub_zero]
  by_cases h : J = ⊥
  · simp [h, idealTerm_bot]
  have h₀ := mt Ideal.absNorm_eq_zero_iff.mp h
  have h₁ := mt Ideal.absNorm_eq_one_iff.mp hu
  have hn : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero h₀
  have hn₂ : (2 : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm J by omega)
  rw [idealTerm,idealTerm,norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast_cpow_of_pos hn,show (-(2 : ℂ)).re = -(2 : ℝ) by norm_num,
    show (-z).re = -(2 : ℝ) + (-t) by rw [Complex.neg_re,hz]; ring,
    Real.rpow_add (Nat.cast_pos.mpr hn), mul_assoc]
  exact mul_le_mul (coeff_le_trivial χ J)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_two hn₂ (neg_nonpos.mpr ht))
      (by positivity)) (by positivity) (norm_nonneg _)

theorem distant_line (H : Hypothesis K) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ χ : HeckeCharacter K, ∀ D : Regularized χ,
      ∀ z : ℂ, z.re = a → 1/2 ≤ ‖D.f z‖ := by
  obtain ⟨D₀⟩ := regularize H (1 : HeckeCharacter K)
  have h₀ : Summable (idealTerm (1 : HeckeCharacter K) 2) :=
    (D₀.series 2 (by norm_num)).summable
  let A := ∑' J, ‖idealTerm (1 : HeckeCharacter K) 2 J‖
  have hlim : Tendsto (fun t : ℝ => A * (2 : ℝ)^(-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp tendsto_neg_atTop_atBot).const_mul A
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))).exists
  refine ⟨2+t,by linarith,?_⟩
  intro χ D z hz
  have hs : HasSum (idealTerm χ z) (D.f z) := D.series z (by linarith)
  have he := (hs.sub (hasSum_ite_eq (⊤ : Ideal (𝓞 K)) (1 : ℂ))).norm_le_of_bounded
    (h₀.norm.hasSum.mul_right ((2 : ℝ)^(-t))) (distant_term χ ht hz)
  have hsmall : ‖D.f z - 1‖ < 1/2 := he.trans_lt ht'
  have htri := norm_add_le (1 - D.f z) (D.f z)
  rw [sub_add_cancel, norm_one, norm_sub_rev] at htri
  linarith

theorem far_log_bound (H : Hypothesis K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : HeckeCharacter K, ∀ D : Regularized χ,
      ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv D.f z‖ ≤ C := by
  obtain ⟨D₀⟩ := regularize H (1 : HeckeCharacter K)
  have h₀ := (D₀.prime_power_series 2 (by norm_num)).summable.norm
  refine ⟨∑' q, ‖powerTerm (1 : HeckeCharacter K) 2 q‖, tsum_nonneg fun _ => norm_nonneg _, ?_⟩
  intro χ D z hz
  have h := D.prime_power_series z (by linarith)
  rw [← norm_neg, ← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum ?_ h₀)
  intro q
  simp only [powerTerm, idealTerm, norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (coeff_dom χ q.1 q.2 q.2) ?_
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  exact Complex.norm_natCast_cpow_le_norm_natCast_cpow_of_pos (powerNorm_pos q)
    (by rw [Complex.neg_re, Complex.neg_re, show (2 : ℂ).re = 2 by norm_num]; exact neg_le_neg hz)

end SarnakK.Hecke
