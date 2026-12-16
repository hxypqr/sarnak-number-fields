module

public import SarnakK.SignBridgeAlignedRemoval
public import SarnakK.SignBridgePair

/-!
# From the residue estimate to the Hilbert energy error

An isometric embedding can put the short boxes in the larger common
space of the two bands. The estimate uses only the selected class.
It applies to mixed inner products as well as to the squared norm
in the removal step.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField OrdinaryLaw WeightedDescent
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {H : ℕ} {T A : Finset (𝓞 K)}
    {q : Ideal (𝓞 K)} {z : ModRing K H} {J : Type}
    {g : 𝓞 K ⧸ q → ↥(cube e H) → ℂ}
    {D : 𝓞 K ⧸ q → J → ↥(cube e H) → ℂ}
    {η W δ : ℝ} {β : Type} [Fintype β]

def alignedWeight (e : Coordinates K) (H : ℕ) (A T : Finset (𝓞 K)) (z : ModRing K H)
    (u : ↥(alignedClass H A z) × ↥(cube e H)) : ℝ :=
  markAt T (u.1.val + u.2.val)

def alignedVector (e : Coordinates K) (H : ℕ) (A : Finset (𝓞 K)) (z : ModRing K H)
    (s : ℝ) (F : 𝓞 K → ↥(cube e H) → ℝ) :
    EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) :=
  scaledRow s (fun n => F n.val)

theorem AlignedRemoval.pair (h : AlignedRemoval e H T A q z g D η W δ)
    (s : ℝ) (F G : 𝓞 K → ↥(cube e H) → ℝ)
    (φ : 𝓞 K → ↥(cube e H) → ℂ)
    (hφ : ∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η)
    (he : ∀ n ∈ alignedClass H A z, ∀ x,
      g (Ideal.Quotient.mk q n) x * φ n x = ((F n x * G n x : ℝ) : ℂ))
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t)) :
    let a := L (alignedVector e H A z s F)
    let b := L (alignedVector e H A z s G)
    |inner ℝ (R a) (R b) - inner ℝ a b| ≤ s^2 * (δ * (A.card + W)) := by
  dsimp only
  rw [hR,hR,L.inner_map_map,L.inner_map_map]
  have hs := scaled_pair_bound s (alignedWeight e H A T z) (fun _ => markAt_nonneg _ _)
    (fun n => F n.val) (fun n => G n.val)
    (fun n x => g (Ideal.Quotient.mk q n.val) x * φ n.val x)
    (fun n => he n.val n.property)
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  have hb := h φ hφ
  rw [← Finset.sum_coe_sort] at hb
  exact hb

theorem AlignedRemoval.remove (h : AlignedRemoval e H T A q z g D η W δ)
    {s ε : ℝ} (hs : s^2 * (δ * (A.card + W)) ≤ ε)
    (F : 𝓞 K → ↥(cube e H) → ℝ) (φ : 𝓞 K → ↥(cube e H) → ℂ)
    (hφ : ∀ n ∈ alignedClass H A z, ∃ j, ∀ x, ‖φ n x - D (Ideal.Quotient.mk q n) j x‖ ≤ η)
    (he : ∀ n ∈ alignedClass H A z, ∀ x,
      g (Ideal.Quotient.mk q n) x * φ n x = ((F n x)^2 : ℝ))
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t))
    {a : EuclideanSpace ℝ β} (ha : a = L (alignedVector e H A z s F)) :
    |‖R a‖^2 - ‖a‖^2| ≤ ε := by
  rw [ha,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact (h.pair s F F φ hφ (fun n hn x => by rw [he n hn x,sq]) L R hR).trans hs

end SarnakK.Hecke
