module

public import SarnakK.SignBridgeHilbert

/-!
# Energy and mixed pairings of a finite collection of cubes

The common scale s may include the square root of a normalization
or a change of volume. No nonemptiness assumption on the collection
of cubes or the cube itself is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

def scaledRow (s : ℝ) (F : I → J → ℝ) : EuclideanSpace ℝ (I × J) :=
  WithLp.toLp 2 fun u => s * F u.1 u.2

theorem scaled_pair (s : ℝ) (w : I × J → ℝ) (hw : ∀ u, 0 ≤ w u) (F G : I → J → ℝ) :
    inner ℝ (weightMap w (scaledRow s F)) (weightMap w (scaledRow s G)) -
      inner ℝ (scaledRow s F) (scaledRow s G) =
    s^2 * (Fintype.card J * ∑ i, 𝔼 j, (w (i,j) - 1) * (F i j * G i j)) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_mul_expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply,conj_trivial,conj_trivial]
  change Real.sqrt (w (i,j)) * (s * G i j) * (Real.sqrt (w (i,j)) * (s * F i j)) -
    s * G i j * (s * F i j) = _
  calc
    _ = s^2 * ((Real.sqrt (w (i,j)))^2 - 1) * (F i j * G i j) := by ring
    _ = _ := by rw [Real.sq_sqrt (hw _)]; ring

theorem scaled_pair_bound (s : ℝ) (w : I × J → ℝ) (hw : ∀ u, 0 ≤ w u)
    (F G : I → J → ℝ) (a : I → J → ℂ)
    (ha : ∀ i j, a i j = ((F i j * G i j : ℝ) : ℂ)) :
    |inner ℝ (weightMap w (scaledRow s F)) (weightMap w (scaledRow s G)) -
      inner ℝ (scaledRow s F) (scaledRow s G)| ≤
    s^2 * (Fintype.card J * ∑ i, ‖𝔼 j, ((w (i,j) - 1 : ℝ) : ℂ) * a i j‖) := by
  rw [scaled_pair s w hw F G,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [ha,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,le_refl]

end SarnakK.WeightedDescent
