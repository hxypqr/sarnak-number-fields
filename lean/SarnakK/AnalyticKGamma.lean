module

public import SarnakK.CharBridgeEquation
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # An elementary entire-plane growth estimate for the reciprocal Gamma function -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex Filter Topology
open scoped Classical

private theorem one_add_norm_exp (w : ℂ) :
    ‖w + 1‖ ≤ Real.exp (w.re + ‖w‖^2 / 2) := by
  have h : ‖w + 1‖ ^ 2 ≤ (Real.exp (w.re + ‖w‖^2 / 2)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, Complex.sq_norm, normSq_add]
    simp only [map_one, mul_one, normSq_eq_norm_sq]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  nlinarith [Real.exp_pos (w.re + ‖w‖^2 / 2), norm_nonneg (w+1)]

private theorem inv_sq_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j+1 : ℕ) : ℝ)⁻¹)^2 ≤ 2 - 2 / ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_product_norm (z : ℂ) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (z / ((j+1:ℕ):ℂ) + 1)‖ ≤
      Real.exp (z.re * (harmonic n:ℝ) + ‖z‖^2) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
    one_add_norm_exp (z / ((j+1:ℕ):ℂ)))).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib]
  have hu : ∑ j ∈ Finset.range n, (z / ((j+1:ℕ):ℂ)).re = z.re * (harmonic n:ℝ) := by
    simp only [div_natCast_re]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Finset.mul_sum, div_eq_mul_inv]
  rw [hu, add_le_add_iff_left]
  have h := (inv_sq_sum n).trans (sub_le_self _ (by positivity))
  calc
    _ = ‖z‖^2 / 2 * ∑ j ∈ Finset.range n, (((j+1:ℕ):ℝ)⁻¹)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_div, norm_natCast, div_eq_mul_inv ‖z‖]
      ring
    _ ≤ ‖z‖^2 / 2 * 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem inv_gamma_seq (z : ℂ) (n : ℕ) :
    (GammaSeq z n)⁻¹ =
      (∏ j ∈ Finset.range n, (z / ((j+1:ℕ):ℂ) + 1)) * z / (n:ℂ)^z := by
  rw [GammaSeq, inv_div, Finset.prod_range_succ', Nat.cast_zero, add_zero,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  have h (j : ℕ) : z / ((j+1:ℕ):ℂ) + 1 = (z + ((j+1:ℕ):ℂ)) / ((j+1:ℕ):ℂ) := by
    rw [add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))]
  simp_rw [h]
  rw [Finset.prod_div_distrib]
  ring

/-- The bound holds even at the nonpositive integers where the reciprocal is zero.
The harmonic term cancels the power of n in Euler's limit formula. -/
theorem reciprocal_gamma_bound (z : ℂ) :
    ‖(Gamma z)⁻¹‖ ≤ Real.exp ((1+‖z‖)^2) := by
  by_cases h : Gamma z = 0
  · rw [h, inv_zero, norm_zero]
    positivity
  refine le_of_tendsto ((GammaSeq_tendsto_Gamma z).inv₀ h).norm ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ : Real.log n ≤ (harmonic n:ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic n)
    exact Real.log_le_log (by positivity) (by norm_num)
  have h₂ := harmonic_le_one_add_log n
  have h₃ : z.re * ((harmonic n:ℝ) - Real.log n) ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_right (re_le_norm z) (sub_nonneg.mpr h₁)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
  rw [inv_gamma_seq, norm_div, norm_mul, norm_natCast_cpow_of_pos hn,
    Real.rpow_def_of_pos (by positivity)]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  refine (mul_le_mul (gamma_product_norm z n)
    (show ‖z‖ ≤ Real.exp ‖z‖ by linarith [Real.add_one_le_exp ‖z‖])
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end SarnakK.Hecke
