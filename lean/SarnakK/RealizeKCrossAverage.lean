module

public import SarnakK.RealizeKLocal

/-!
# Averaging an invariant factor against arbitrary shifts

No uniformity or regularity of the shift distribution is needed. The
indexing sets of the two shifts can therefore be chosen to suit a
later symmetry argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

theorem complex_square (u : I → ℂ) :
    ((‖𝔼 i, u i‖^2:ℝ):ℂ) = 𝔼 i, 𝔼 j, u i * conj (u j) := by
  have hc : conj (𝔼 i, u i) = 𝔼 i, conj (u i) := by
    simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [Complex.ofReal_pow,← Complex.mul_conj',hc,Finset.expect_mul]
  simp_rw [Finset.mul_expect]

theorem norm_average (u : I → ℂ) : ‖𝔼 i, u i‖ ≤ 𝔼 i, ‖u i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem double_norm (F : I → J → ℂ) :
    ‖𝔼 i, 𝔼 j, F i j‖ ≤ 𝔼 i, 𝔼 j, ‖F i j‖ :=
  (norm_average _).trans (Finset.expect_le_expect fun _ _ => norm_average _)

theorem strip_factor [Nonempty X] {B : X → ℂ} (hb : ∀ x, ‖B x‖ ≤ 1) (F : X → I → ℂ) :
    ‖𝔼 x, (𝔼 i, F x i) * B x‖^2 ≤
      ‖𝔼 x, 𝔼 i, 𝔼 j, F x i * conj (F x j)‖ := by
  have h : ‖𝔼 x, (𝔼 i, F x i) * B x‖ ≤ 𝔼 x, ‖𝔼 i, F x i‖ := by
    refine (norm_average _).trans (Finset.expect_le_expect fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((square_average _).trans ?_)
  simp_rw [← complex_square]
  have he : (𝔼 x, ((‖𝔼 i, F x i‖^2:ℝ):ℂ)) = ((𝔼 x, ‖𝔼 i, F x i‖^2:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

theorem cross_average [AddCommGroup X] [Nonempty I] (s : I → X) {B : X → ℂ}
    (hb : ∀ x, ‖B x‖ ≤ 1) (F : X → X → ℂ) :
    ‖𝔼 h, 𝔼 x, F h x * B (x+h)‖^2 ≤
      𝔼 h, 𝔼 x, ‖𝔼 i, 𝔼 j, F (h+s i) (x+s j) * conj (F (h+s j) (x+s i))‖ := by
  let C (p : X × X) := B (p.2+p.1)
  let U (p : X × X) (i : I) := F (p.1+s i) (p.2-s i)
  have he : (𝔼 h, 𝔼 x, F h x * B (x+h)) = 𝔼 p, (𝔼 i, U p i) * C p := by
    simp_rw [Finset.expect_mul]
    rw [Finset.expect_comm Finset.univ Finset.univ (fun p i => U p i * C p)]
    conv_lhs => rw [← Fintype.expect_const (ι := I) (𝔼 h, 𝔼 x, F h x * B (x+h))]
    refine Finset.expect_congr rfl fun i _ => ?_
    rw [← Finset.univ_product_univ,Finset.expect_product]
    symm
    refine Fintype.expect_equiv (Equiv.addRight (s i)) _ _ fun h => ?_
    refine Fintype.expect_equiv (Equiv.addRight (-s i)) _ _ fun x => ?_
    simp only [U,C,Equiv.coe_addRight,sub_eq_add_neg]
    rw [show x + -s i + (h+s i) = x+h by abel]
  rw [he]
  refine (strip_factor (B := C) (fun _ => hb _) U).trans ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply le_trans _ (double_norm _)
  apply le_of_eq
  congr 1
  refine Finset.expect_congr rfl fun h _ => ?_
  conv_lhs =>
    rw [Finset.expect_comm]
    arg 2; ext i; rw [Finset.expect_comm]
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2; ext i; rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (s i + s j)) _ _ fun x => ?_
  simp only [U,Equiv.coe_addRight]
  rw [show x + (s i+s j) - s i = x+s j by abel,show x + (s i+s j) - s j = x+s i by abel]

end SarnakK.Hecke.CoordinateInverse.Derivative
