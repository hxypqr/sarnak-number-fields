module

public import SarnakK.SignBridgeDiagonal
public import SarnakK.SignBridgeEnergy

/-!
# Diagonal Gram entries from aligned variances

The estimates are uniform in all words bounded by one. Multiplication
by a square-root weight and isometric placement in a common ambient
space are allowed before measuring the energy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField WeightedDescent Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {H : ℕ} {A T : Finset (𝓞 K)}
    {z : ModRing K H} {u : 𝓞 K → ℝ} {f : 𝓞 K → ↥(cube e H) → ℝ}
    {B : ℝ} {β : Type} [Fintype β]

theorem AlignedVariance.norm_sq (h : AlignedVariance e H A z u f B)
    (s : ℝ) (F : 𝓞 K → ↥(cube e H) → ℝ)
    (hF : ∀ n ∈ alignedClass H A z, ∀ x, |F n x| ≤ 1)
    (hu : ∀ n, 0 ≤ u n) :
    ‖weightMap (fun a : ↥(alignedClass H A z) × ↥(cube e H) => u (a.1.val + a.2.val))
      (alignedVector e H A z s (f * F))‖^2 ≤ s^2 * B := by
  unfold AlignedVariance at h
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  have hc : (H : ℝ)^Module.finrank ℚ K = Fintype.card ↥(cube e H) := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  rw [← Finset.sum_coe_sort,hc,Finset.mul_sum] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Fintype.card_mul_expect,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  change (Real.sqrt (u (n.val + x.val)) * (s * (f n.val x * F n.val x)))^2 ≤ _
  have hs : (F n.val x)^2 ≤ 1 :=
    (sq_le_sq.mpr (by rw [abs_one]; exact hF n.val n.property x)).trans_eq (one_pow _)
  calc
    _ = s^2 * (u (n.val + x.val) * (f n.val x)^2) * (F n.val x)^2 := by
      rw [mul_pow,Real.sq_sqrt (hu _)]
      ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _)
      (mul_nonneg (hu _) (sq_nonneg _))) hs

theorem AlignedVariance.unweighted (h : AlignedVariance e H A z (fun _ => 1) f B)
    (s : ℝ) (F : 𝓞 K → ↥(cube e H) → ℝ)
    (hF : ∀ n ∈ alignedClass H A z, ∀ x, |F n x| ≤ 1)
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    ‖L (alignedVector e H A z s (f * F))‖^2 ≤ s^2 * B := by
  have h₁ (v : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H))) :
      weightMap (fun _ => 1) v = v := by
    ext i
    change Real.sqrt 1 * v i = v i
    rw [Real.sqrt_one,one_mul]
  rw [L.norm_map,← h₁ (alignedVector e H A z s (f * F))]
  exact h.norm_sq s F hF (fun _ => zero_le_one)

theorem AlignedVariance.weighted (h : AlignedVariance e H A z (markAt T) f B)
    (s : ℝ) (F : 𝓞 K → ↥(cube e H) → ℝ)
    (hF : ∀ n ∈ alignedClass H A z, ∀ x, |F n x| ≤ 1)
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t)) :
    ‖R (L (alignedVector e H A z s (f * F)))‖^2 ≤ s^2 * B := by
  rw [hR,L.norm_map]
  exact h.norm_sq s F hF (markAt_nonneg T)

end SarnakK.OrdinaryLaw
