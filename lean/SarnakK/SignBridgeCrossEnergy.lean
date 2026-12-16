module

public import SarnakK.SignBridgeCrossAligned
public import SarnakK.SignBridgeEnergy

/-!
# Mixed Gram entries for the weighted and unweighted families

The auxiliary factors are recorded separately from the bounded
words. First remove one of the two bands in the unweighted pairing.
To lift this to the weighted pairing, charge the error for removing
the large mark from the product of the two auxiliary bands.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped BigOperators

theorem scaled_pair_unweighted {I J : Type} [Fintype I] [Fintype J] (s : ℝ)
    (F G : I → J → ℝ) (a : I → J → ℂ)
    (ha : ∀ i j, a i j = ((F i j * G i j : ℝ) : ℂ)) :
    |inner ℝ (scaledRow s F) (scaledRow s G)| ≤
    s^2 * (Fintype.card J * ∑ i, ‖𝔼 j, a i j‖) := by
  have h0 (t : EuclideanSpace ℝ (I × J)) : weightMap (fun _ => 0) t = 0 := by
    ext u
    change Real.sqrt 0 * t u = 0
    rw [Real.sqrt_zero,zero_mul]
  have h := scaled_pair_bound s (fun _ => 0) (fun _ => le_rfl) F G a ha
  simp only [h0,inner_zero_left,zero_sub,abs_neg,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_mul,Finset.expect_neg_distrib,norm_neg] at h
  exact h

end SarnakK.WeightedDescent

namespace SarnakK.OrdinaryLaw
open NumberField WeightedDescent Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {H : ℕ} {A T : Finset (𝓞 K)}
    {q p : Ideal (𝓞 K)} {z : ModRing K H} {J I : Type}
    {f g : 𝓞 K → ↥(cube e H) → ℝ}
    {D : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ}
    {η E : ℝ} {β : Type} [Fintype β]

theorem CrossRemoval.pair (h : CrossRemoval e H A q z f g D η E)
    (s : ℝ) (F G : 𝓞 K → ↥(cube e H) → ℝ)
    (φ : 𝓞 K → ↥(cube e H) → ℂ)
    (hφ : ∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η)
    (he : ∀ n ∈ alignedClass H A z, ∀ x, φ n x = ((F n x * G n x : ℝ) : ℂ))
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    let a := L (alignedVector e H A z s (f * F))
    let b := L (alignedVector e H A z s (g * G))
    |inner ℝ a b| ≤ s^2 * E := by
  dsimp only
  rw [L.inner_map_map]
  have hs := scaled_pair_unweighted s
    (fun n : ↥(alignedClass H A z) => (f * F) n.val) (fun n => (g * G) n.val)
    (fun n x => ((f n.val x * g n.val x : ℝ) : ℂ) * φ n.val x)
    (fun n x => by
      rw [he n.val n.property x,← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (mul_mul_mul_comm _ _ _ _))
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  have hb := h φ hφ
  rw [← Finset.sum_coe_sort] at hb
  exact hb

theorem CrossRemoval.weighted (h : CrossRemoval e H A q z f g D η E)
    {r : 𝓞 K ⧸ p → ↥(cube e H) → ℂ} {N : 𝓞 K ⧸ p → I → ↥(cube e H) → ℂ}
    {θ W δ : ℝ} (hw : AlignedRemoval e H T A p z r N θ W δ)
    (hr : ∀ n ∈ alignedClass H A z, ∀ x,
      r (Ideal.Quotient.mk p n) x = ((f n x * g n x : ℝ) : ℂ))
    (s : ℝ) (F G : 𝓞 K → ↥(cube e H) → ℝ)
    (φ : 𝓞 K → ↥(cube e H) → ℂ)
    (hφ : ∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η)
    (hφ' : ∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - N (Ideal.Quotient.mk p n) j x‖ ≤ θ)
    (he : ∀ n ∈ alignedClass H A z, ∀ x, φ n x = ((F n x * G n x : ℝ) : ℂ))
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t)) :
    let a := L (alignedVector e H A z s (f * F))
    let b := L (alignedVector e H A z s (g * G))
    |inner ℝ (R a) (R b)| ≤ s^2 * (δ * (A.card + W) + E) := by
  have h0 := h.pair s F G φ hφ he L
  have h1 := hw.pair s (f * F) (g * G) φ hφ' (fun n hn x => by
    rw [hr n hn x,he n hn x,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (mul_mul_mul_comm _ _ _ _)) L R hR
  dsimp only at h0 h1 ⊢
  rw [mul_add]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h1)).trans (add_le_add le_rfl h0)

end SarnakK.OrdinaryLaw
