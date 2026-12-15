module

public import SarnakK.ClosedMatrix

/-!
# Separating the rational column and removing the terminal edge error

The adjugate of the difference of the two substitutions supplies the
integer numerator. The determinant itself clears all coordinates.
On an edge, the product of the two endpoint determinants therefore
clears the residual vector, even when these determinants have common
prime factors. Contraction strictly below the first nonzero integral
norm then makes the vector vanish.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix
open scoped NumberField BigOperators

variable {ι : Type*} [Fintype ι]

def column (z : ι → ℤ) : ι → ℝ := fun i => z i

def applyReal (B : Matrix ι ι ℤ) (x : ι → ℝ) : ι → ℝ :=
  B.map (Int.castRingHom ℝ) *ᵥ x

def IntegralOver (n : ℤ) (x : ι → ℝ) : Prop :=
  ∃ z : ι → ℤ, (n : ℝ) • x = column z

theorem applyReal_add (B : Matrix ι ι ℤ) (x y : ι → ℝ) :
    applyReal B (x + y) = applyReal B x + applyReal B y := by
  simp only [applyReal, mulVec_add]

theorem applyReal_sub (B : Matrix ι ι ℤ) (x y : ι → ℝ) :
    applyReal B (x - y) = applyReal B x - applyReal B y := by
  simp only [applyReal, mulVec_sub]

theorem applyReal_smul (B : Matrix ι ι ℤ) (c : ℝ) (x : ι → ℝ) :
    applyReal B (c • x) = c • applyReal B x := by
  funext i
  change (∑ j, (B i j : ℝ) * (c * x j)) = c * ∑ j, (B i j : ℝ) * x j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem applyReal_column (B : Matrix ι ι ℤ) (z : ι → ℤ) :
    applyReal B (column z) = column (B *ᵥ z) := by
  funext i
  exact ((Int.castRingHom ℝ).map_mulVec B z i).symm

theorem applyReal_bound (B : Matrix ι ι ℤ) {C : ℝ} (hc : 0 ≤ C)
    (hB : ∀ i, (∑ j, |(B i j : ℝ)|) ≤ C) (x : ι → ℝ) :
    ‖applyReal B x‖ ≤ C * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).mpr fun i => ?_
  change ‖∑ j, (B i j : ℝ) * x j‖ ≤ C * ‖x‖
  calc
    _ ≤ ∑ j, ‖(B i j : ℝ) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |(B i j : ℝ)| * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Real.norm_eq_abs (B i j : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ C * ‖x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _)

theorem integer_separation {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (show (n : ℝ) < 0 by exact_mod_cast h)]
    exact_mod_cast (show (1 : ℤ) ≤ -n by omega)
  · rw [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h)]
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)

theorem IntegralOver.zero_of_small {n : ℤ} {x : ι → ℝ} (h : IntegralOver n x)
    (hn : n ≠ 0) (hs : |(n : ℝ)| * ‖x‖ < 1) : x = 0 := by
  obtain ⟨z, hz⟩ := h
  have hsmall : ‖column z‖ < 1 := by
    rw [← hz, norm_smul, Real.norm_eq_abs]
    exact hs
  have hzero : column z = 0 := by
    funext i
    have hi : z i = 0 := by
      by_contra hne
      have h₁ : 1 ≤ ‖column z i‖ := by
        rw [Real.norm_eq_abs]
        exact integer_separation hne
      exact hsmall.not_ge (h₁.trans (norm_le_pi_norm (column z) i))
    simp [column, hi]
  rw [hzero] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn)

/-- The two denominators need not be positive, reduced or coprime. -/
theorem IntegralOver.discrepancy {m n : ℤ} {u v : ι → ℝ} (hu : IntegralOver m u)
    (hv : IntegralOver n v) (Q P : Matrix ι ι ℤ) (b : ι → ℤ) :
    IntegralOver (m * n) (applyReal Q u - applyReal P v - column b) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  have h₁ : (m : ℝ) • applyReal Q u = column (Q *ᵥ x) := by
    rw [← applyReal_smul, hx, applyReal_column]
  have h₂ : (n : ℝ) • applyReal P v = column (P *ᵥ y) := by
    rw [← applyReal_smul, hy, applyReal_column]
  refine ⟨fun i => n * (Q *ᵥ x) i - m * (P *ᵥ y) i - m * n * b i, ?_⟩
  funext i
  have h₃ : (m : ℝ) * applyReal Q u i = ((Q *ᵥ x) i : ℝ) := congrFun h₁ i
  have h₄ : (n : ℝ) * applyReal P v i = ((P *ᵥ y) i : ℝ) := congrFun h₂ i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, column, Int.cast_mul, Int.cast_sub]
  linear_combination (n : ℝ) * h₃ - (m : ℝ) * h₄

variable [DecidableEq ι]

theorem applyReal_mul (B C : Matrix ι ι ℤ) (x : ι → ℝ) :
    applyReal (B * C) x = applyReal B (applyReal C x) := by
  let f := Int.castRingHom ℝ
  change f.mapMatrix (B * C) *ᵥ x = f.mapMatrix B *ᵥ (f.mapMatrix C *ᵥ x)
  rw [map_mul, mulVec_mulVec]

theorem applyReal_scalar (n : ℤ) (x : ι → ℝ) :
    applyReal (n • (1 : Matrix ι ι ℤ)) x = (n : ℝ) • x := by
  let f := Int.castRingHom ℝ
  change f.mapMatrix (n • (1 : Matrix ι ι ℤ)) *ᵥ x = (n : ℝ) • x
  rw [map_zsmul, map_one]
  conv_rhs => rw [← one_mulVec x]
  funext i
  change (∑ j, (n • (1 : Matrix ι ι ℝ) i j) * x j) =
    (n : ℝ) * ∑ j, (1 : Matrix ι ι ℝ) i j * x j
  simp only [zsmul_eq_mul, Finset.mul_sum, mul_assoc]

theorem adjugate_comm {B W : Matrix ι ι ℤ} (hd : B.det ≠ 0) (hc : B * W = W * B) :
    B.adjugate * W = W * B.adjugate := by
  have hr : IsLeftRegular B.det := fun _ _ e => mul_left_cancel₀ hd e
  refine (Matrix.isRegular_of_isLeftRegular_det hr).left ?_
  change B * (B.adjugate * W) = B * (W * B.adjugate)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc B W, hc, Matrix.mul_assoc W,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- The numerator is the adjugate applied to the integer witness. -/
theorem rational_column {B W : Matrix ι ι ℤ} (hd : B.det ≠ 0) (hc : B * W = W * B)
    (x e : ι → ℝ) (z : ι → ℤ) (hx : applyReal B x = column (W *ᵥ z) + e) :
    ∃ u w : ι → ℝ, IntegralOver B.det u ∧ x = applyReal W u + w ∧
      ‖w‖ ≤ ‖applyReal B.adjugate e‖ := by
  have heq : (B.det : ℝ) • x =
      applyReal W (column (B.adjugate *ᵥ z)) + applyReal B.adjugate e := by
    rw [← applyReal_scalar, ← Matrix.adjugate_mul, applyReal_mul, hx,
      applyReal_add, applyReal_column, mulVec_mulVec, adjugate_comm hd hc,
      ← mulVec_mulVec, applyReal_column]
  have hne : (B.det : ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨(B.det : ℝ)⁻¹ • column (B.adjugate *ᵥ z),
    (B.det : ℝ)⁻¹ • applyReal B.adjugate e, ⟨B.adjugate *ᵥ z, ?_⟩, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  · rw [applyReal_smul, ← smul_add, ← heq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (integer_separation hd))

variable {K : Type} [Field K] {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}
    (hA : ColourMatrix A d)
include hA

/-- Apply this with the products R and S from two paths and the
integer witness and error supplied by closed_telescope_bound. -/
theorem terminal_decomposition (M R S : 𝓞 K) (x : ι → ℝ)
    (hd : (A R - A S).det ≠ 0) {C H : ℝ} (hc : 0 ≤ C)
    (hadj : ∀ i, (∑ j, |((A R - A S).adjugate i j : ℝ)|) ≤ C)
    (hclosed : ∃ b : ι → ℤ, ∃ e : ι → ℝ, applyReal (A R - A S) x =
      column (A M *ᵥ b) + e ∧ ‖e‖ ≤ H) :
    ∃ u w : ι → ℝ, IntegralOver (A R - A S).det u ∧ x = applyReal (A M) u + w ∧
      ‖w‖ ≤ C * H := by
  obtain ⟨b, e, hx, he⟩ := hclosed
  have hcomm : (A R - A S) * A M = A M * (A R - A S) := by
    rw [sub_mul, mul_sub, hA.comm R M, hA.comm S M]
  obtain ⟨u, w, hu, hxu, hw⟩ := rational_column hd hcomm x e b hx
  exact ⟨u, w, hu, hxu, hw.trans ((applyReal_bound _ hc hadj e).trans
    (mul_le_mul_of_nonneg_left he hc))⟩

/-- At the final level, the inverse norm times the total error and
the two denominators is strictly below one. All terms of the error
come from the terminal edge and the two endpoint decompositions. -/
theorem terminal_edge (M p q : 𝓞 K) (x y u v w t e : ι → ℝ) (b : ι → ℤ)
    (hxy : applyReal (A q) x - applyReal (A p) y = column (A M *ᵥ b) + e)
    (hx : x = applyReal (A M) u + w) (hy : y = applyReal (A M) v + t)
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (hu : IntegralOver m u) (hv : IntegralOver n v)
    {C : ℝ} (hc : 0 ≤ C) (hinv : ∀ z, ‖z‖ ≤ C * ‖applyReal (A M) z‖)
    (hsmall : |((m * n : ℤ) : ℝ)| *
      (C * (‖e‖ + ‖applyReal (A q) w‖ + ‖applyReal (A p) t‖)) < 1) :
    applyReal (A q) u - applyReal (A p) v = column b := by
  let z := applyReal (A q) u - applyReal (A p) v - column b
  have hz : applyReal (A M) z = e - applyReal (A q) w + applyReal (A p) t := by
    rw [hx, hy, applyReal_add, applyReal_add, ← applyReal_mul, ← applyReal_mul,
      hA.comm q M, hA.comm p M, applyReal_mul, applyReal_mul] at hxy
    unfold z
    rw [applyReal_sub, applyReal_sub, applyReal_column]
    calc
      _ = (applyReal (A M) (applyReal (A q) u) + applyReal (A q) w -
            (applyReal (A M) (applyReal (A p) v) + applyReal (A p) t)) -
            column (A M *ᵥ b) - applyReal (A q) w + applyReal (A p) t := by abel
      _ = _ := by rw [hxy]; abel
  have hnorm : ‖applyReal (A M) z‖ ≤ ‖e‖ + ‖applyReal (A q) w‖ + ‖applyReal (A p) t‖ := by
    rw [hz]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine sub_eq_zero.mp ((hu.discrepancy hv (A q) (A p) b).zero_of_small
    (mul_ne_zero hm hn) ?_)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((hinv z).trans (mul_le_mul_of_nonneg_left hnorm hc)) (abs_nonneg _)) hsmall

end SarnakK.ColourMatrix
