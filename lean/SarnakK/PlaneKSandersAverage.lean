module

public import SarnakK.RealizeKBohrAdd
public import SarnakK.PlaneKBohrFourier

/-!
# Exponential averages on finite sets

The estimates use normalized counting measure throughout. In particular
embedding a set of relative density at least 1/r costs at most a factor
r on the mean of any nonnegative function.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}

theorem mean_embed [Nonempty X] (ι : X → Y) (hi : Function.Injective ι)
    (hr : (Fintype.card Y:ℝ) ≤ r * Fintype.card X)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 x, f (ι x)) ≤ r * 𝔼 y, f y := by
  have hm : 0 ≤ 𝔼 y, f y := Finset.expect_nonneg fun _ _ => hf _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card X:ℝ))
  rw [← mul_assoc,mul_comm _ r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hm)
  rw [Fintype.card_mul_expect,Fintype.card_mul_expect,← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun y _ _ => hf y)

theorem exp_mean [Nonempty X] (f : X → ℝ) :
    exp (𝔼 x, f x) ≤ 𝔼 x, exp (f x) := by
  let μ := 𝔼 x, f x
  have h (x) : exp μ * (f x - μ + 1) ≤ exp (f x) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos μ).le).trans ?_
    rw [← exp_add,add_sub_cancel]
  refine le_trans ?_ (Finset.expect_le_expect fun x _ => h x)
  rw [← Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const]
  simp [μ]

theorem binary_le_exp (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  rw [← mul_one (k:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _

theorem mean_product (f : X → ℝ) (n : ℕ) :
    (𝔼 a : Fin n → X, ∏ i, f (a i)) = (𝔼 x, f x)^n := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,Fintype.card_fin]
  have h := Fintype.prod_sum (ι := Fin n) (κ := fun _ => X) (fun _ x => f x)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [← h,div_pow]

theorem exp_centered [Nonempty X] {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) :
    (𝔼 x, exp (t * (f x - 𝔼 y, f y))) ≤ exp (t^2) := by
  let μ := 𝔼 y, f y
  have h₀ : 0 ≤ μ := Finset.expect_nonneg fun x _ => (hf x).1
  have h₁ : μ ≤ 1 := Finset.expect_le Finset.univ_nonempty fun x _ => (hf x).2
  have h (x) : exp (t*(f x-μ)) ≤ 1 + t*(f x-μ) + t^2 := by
    have h₂ : |f x-μ| ≤ 1 := abs_le.mpr ⟨by linarith [(hf x).1],by linarith [(hf x).2]⟩
    have h₃ : |t*(f x-μ)| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₂
    have h₄ := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h₃.trans ht))
    nlinarith [sq_le_sq.mpr h₃]
  refine (Finset.expect_le_expect fun x _ => h x).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_sub_distrib,Fintype.expect_const,Fintype.expect_const,Fintype.expect_const]
  unfold μ
  linarith [add_one_le_exp (t^2)]

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
