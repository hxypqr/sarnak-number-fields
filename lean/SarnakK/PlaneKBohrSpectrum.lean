module

public import SarnakK.PlaneKBohrFourier

/-!
# Spectral concentration and a Bohr neighbourhood of nonvanishing
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators ComplexConjugate _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ} {f : G → ℂ}

def spectrum (f : G → ℂ) (δ : ℝ) :=
  Finset.univ.filter fun χ : AddChar G ℂ => δ^3/8 ≤ ‖coefficient f χ‖^2

theorem spectrum_card (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ((spectrum f δ).card:ℝ) ≤ 8/δ^3 := by
  rw [le_div_iff₀ (by positivity)]
  have h : ((spectrum f δ).card:ℝ) * (δ^3/8) ≤ 1 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (sum_le_sum (fun _ h => (mem_filter.mp h).2)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [parseval]
    exact expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf _)
  linarith

theorem spectrum_term (hδ : 0 < δ) {x : G}
    (hx : ∀ χ ∈ spectrum f δ, ‖χ x - 1‖ ≤ 1/4) (χ : AddChar G ℂ) :
    ‖((‖coefficient f χ‖^4:ℝ):ℂ) * χ x - ((‖coefficient f χ‖^4:ℝ):ℂ)‖ ≤
      ‖coefficient f χ‖^4/4 + (δ^3/4)*‖coefficient f χ‖^2 := by
  rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  by_cases hh : δ^3/8 ≤ ‖coefficient f χ‖^2
  · refine (mul_le_mul_of_nonneg_left (hx χ (mem_filter.mpr ⟨mem_univ _,hh⟩))
      (by positivity : 0 ≤ ‖coefficient f χ‖^4)).trans ?_
    rw [mul_one_div]
    exact le_add_of_nonneg_right (by positivity)
  have hb : ‖χ x - 1‖ ≤ 2 := (norm_sub_le ..).trans (by simp; norm_num)
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖coefficient f χ‖^4)).trans ?_
  linarith [show 0 ≤ ‖coefficient f χ‖^4 by positivity, mul_le_mul_of_nonneg_right (not_le.mp hh).le (sq_nonneg ‖coefficient f χ‖)]

theorem spectrum_support (hδ : 0 < δ) (hm : δ ≤ ‖coefficient f 0‖)
    (h₂ : (𝔼 y, ‖f y‖^2) ≤ ‖coefficient f 0‖)
    {x : G} (hx : ∀ χ ∈ spectrum f δ, ‖χ x - 1‖ ≤ 1/4) :
    autocorrelation (autocorrelation f) (-x) ≠ 0 := by
  let W := ∑ χ : AddChar G ℂ, ‖coefficient f χ‖^4
  have h₀ : ‖coefficient f 0‖^4 ≤ W :=
    single_le_sum (f:=fun χ => ‖coefficient f χ‖^4) (fun _ _ => by positivity) (mem_univ (0 : AddChar G ℂ))
  have hp : 0 < W := lt_of_lt_of_le (pow_pos (hδ.trans_le hm) _) h₀
  have h₁ : δ^3 * ∑ χ : AddChar G ℂ, ‖coefficient f χ‖^2 ≤ W := by
    rw [parseval]
    exact (mul_le_mul (pow_le_pow_left₀ hδ.le hm _) h₂
      (Finset.expect_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans
      ((pow_succ _ 3).symm.le.trans h₀)
  have h := (norm_sum_le _ _).trans (sum_le_sum (s:=Finset.univ) fun χ _ =>
    spectrum_term hδ hx χ)
  rw [sum_sub_distrib,fourier_double,← Complex.ofReal_sum,sum_add_distrib,
    ← Finset.sum_div,← Finset.mul_sum] at h
  intro he
  rw [he,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le] at h
  change W ≤ W/4 + (δ^3/4)*_ at h
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative
