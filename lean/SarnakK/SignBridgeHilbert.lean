module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# A finite real Hilbert model for weighted complex sign tests

The scaling by the square root of the sample size changes a counting
inner product to a probability inner product. A single phase per row
converts its complex modulus to a real pairing without any loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped BigOperators ComplexConjugate

theorem sign_rotation (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (a*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0,by simp,by simp [h]⟩
  have hn := (norm_pos_iff.mpr h).ne'
  refine ⟨conj z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self hn]
  · rw [div_mul_eq_mul_div,mul_comm (conj z) z,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_div,sq,mul_div_cancel_right₀ _ hn,
      Complex.ofReal_re]

variable {I J : Type} [Fintype I] [Fintype J]

def unitVector (f : I → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => Real.sqrt (Fintype.card I : ℝ)⁻¹ * f i

def weightMap (w : I → ℝ) : EuclideanSpace ℝ I →+ EuclideanSpace ℝ I where
  toFun x := WithLp.toLp 2 fun i => Real.sqrt (w i) * x i
  map_zero' := by ext i; exact mul_zero _
  map_add' x y := by ext i; exact mul_add _ _ _

theorem unitVector_energy (f : I → ℝ) :
    ‖unitVector f‖ ^ 2 = 𝔼 i, f i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Real.sqrt (Fintype.card I : ℝ)⁻¹ * f i)^2 = _
  rw [mul_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv,mul_comm]

theorem unitVector_energy_le [Nonempty I] (f w : I → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hw : ∀ i, 0 ≤ w i) :
    ‖weightMap w (unitVector f)‖^2 ≤ 𝔼 i, w i := by
  have he : weightMap w (unitVector f) = unitVector (fun i => Real.sqrt (w i) * f i) := by
    ext i
    exact mul_left_comm _ _ _
  rw [he,unitVector_energy]
  refine Finset.expect_le_expect fun i _ => ?_
  rw [mul_pow,Real.sq_sqrt (hw i)]
  exact mul_le_of_le_one_right (hw i) (by nlinarith [hf i,sq_abs (f i),abs_nonneg (f i)])

theorem unitVector_bounded [Nonempty I] (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ‖unitVector f‖^2 ≤ 1 := by
  rw [unitVector_energy]
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) ?_).trans_eq (Fintype.expect_const _)
  intro i _
  nlinarith [hf i,sq_abs (f i),abs_nonneg (f i)]

theorem weighted_real_pair (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    inner ℝ (weightMap w (unitVector f)) (weightMap w (unitVector g)) =
      𝔼 i, w i * (f i * g i) := by
  rw [PiLp.inner_apply,Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,conj_trivial]
  let q := Real.sqrt (Fintype.card I : ℝ)⁻¹
  change Real.sqrt (w i) * (q * g i) * (Real.sqrt (w i) * (q * f i)) = _
  calc
    _ = Real.sqrt (w i)^2 * q^2 * (f i * g i) := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i),show q^2 = _ from Real.sq_sqrt
                  (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity)]; ring

theorem average_rows (f : I × J → ℝ) :
    (𝔼 u, f u) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem rotate_row (w f : J → ℝ) (a : ℂ) (φ : J → ℂ) :
    (𝔼 j, w j * (f j * (a * φ j).re)) =
      (a * 𝔼 j, (w j : ℂ) * ((f j : ℂ) * φ j)).re := by
  rw [Finset.mul_expect]
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_div,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def rowVector (a : I → ℂ) (φ : I → J → ℂ) : EuclideanSpace ℝ (I × J) :=
  unitVector fun u => (a u.1 * φ u.1 u.2).re

theorem rowVector_bounded [Nonempty I] [Nonempty J] {a : I → ℂ} {φ : I → J → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hφ : ∀ i j, ‖φ i j‖ ≤ 1) :
    ‖rowVector a φ‖^2 ≤ 1 := by
  refine unitVector_bounded _ (fun u => (Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hφ _ _)).trans (ha _)

theorem rowVector_select (w f : I × J → ℝ) (hw : ∀ i, 0 ≤ w i) (φ : I → J → ℂ) :
    ∃ a : I → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧
      inner ℝ (weightMap w (unitVector f)) (weightMap w (rowVector a φ)) =
        𝔼 i, ‖𝔼 j, (w (i,j) : ℂ) * ((f (i,j) : ℂ) * φ i j)‖ := by
  have h (i : I) := sign_rotation (𝔼 j, (w (i,j) : ℂ) * ((f (i,j) : ℂ) * φ i j))
  choose a ha he using h
  refine ⟨a,ha,?_⟩
  unfold rowVector
  rw [weighted_real_pair _ _ _ hw,average_rows]
  refine Finset.expect_congr rfl fun i _ => ?_
  exact (rotate_row (fun j => w (i,j)) (fun j => f (i,j)) (a i) (φ i)).trans (he i)

end SarnakK.WeightedDescent
