module

public import SarnakK.SignBridgeAuxTop
public import SarnakK.SignBridgeFamily

/-!
# Building the weighted Gram family from arithmetic data

A single bound on the normalized volume controls every diagonal.
The two removal errors add on each off-diagonal entry. All embeddings,
normalizations and alignment classes may be chosen after the window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.AuxiliaryBands
open Filter Topology NumberField Hecke WeightedDescent
open scoped Classical BigOperators

variable {K α β : Type} [Field K] [NumberField K] [Fintype α] [Fintype β]
    {H : ℕ} {T : Finset (𝓞 K)}
    (U : AuxiliaryBands α H T) (e : Coordinates K)
    (S : Set (↥(cube e H) → ℝ))

def frame (A : Finset (𝓞 K)) (z : ModRing K H) (s : ℝ)
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β)
    (R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t))
    (hs : S.Nonempty) (hb : ∀ F ∈ S, ∀ x, |F x| ≤ 1) : AlignedGram K α β :=
  ⟨e,H,A,T,z,s,L,R,hR,S,hs,hb,U.site e⟩

def Entries (A : Finset (𝓞 K)) (W B δ : ℝ) : Prop :=
  ∀ (z : ModRing K H) (s : ℝ), s^2 * (A.card + W) ≤ B →
  ∀ {E : Type} [Fintype E]
    (L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ E)
    (R : EuclideanSpace ℝ E →+ EuclideanSpace ℝ E)
    (hR : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t))
    (hs : S.Nonempty) (hb : ∀ F ∈ S, ∀ x, |F x| ≤ 1),
    let C := U.frame e S A z s L R hR hs hb
    (∀ i, C.Diagonal i (U.V i) B) ∧ (∀ i j, i ≠ j → C.Mixed i j δ)

private theorem diagonal_cost {V s A W B : ℝ} (hv : 0 < V) (hv' : V ≤ 1)
    (hw : 0 ≤ W) (h : s^2 * (A+W) ≤ B) :
    V * (s^2 * (A * V⁻¹ + 1 * W)) ≤ B := by
  calc
    _ = s^2 * (A + V * W) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left hw hv')) (sq_nonneg _)).trans h

private theorem mixed_cost {s A W B δ d : ℝ} (hd : d ≤ δ) (hδ : 0 < δ)
    (ha : 0 ≤ A) (h : s^2 * (A+W) ≤ B) :
    s^2 * (δ * (A + W) + (A * d + δ * W)) ≤ 2*δ*B := by
  calc
    _ ≤ s^2 * (δ * (A + W) + (A * δ + δ * W)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left hd ha) le_rfl)) (sq_nonneg _)
    _ = 2 * δ * (s^2 * (A+W)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 2000000 in
theorem entries {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (hH : 0 < H) [Nonempty ↥T]
    [∀ y : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K)))]
    {L c G C B : ℝ} (ht : TopCap e H T L c) (hg : 0 ≤ G)
    (hn : ∀ x, (Ideal.absNorm (U.ideal x) : ℝ) ≤ G) (hc : U.packed e C)
    (hv : ∀ i, U.V i ≤ 1)
    {J : Type} [Fintype J] [Nonempty J] {D : J → ↥(cube e H) → ℂ}
    {η a b δ : ℝ} (hD : WordNet S D η) (hη : 0 ≤ η) (hδ : 0 < δ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (h₁ : (Fintype.card (J × J) : ℝ) ≤ Real.exp (a^2/8 * T.card))
    (h₂ : 2 ≤ a * (a^2/8 * T.card))
    (h₃ : (L+c+1)*(G+1)^2*(4*a+2*η) ≤ δ)
    (h₄ : ∀ i, (Fintype.card (J × J) : ℝ) ≤ Real.exp (b^2/8 * (U.P i).card))
    (h₅ : ∀ i, 2 ≤ b * (b^2/8 * (U.P i).card))
    (h₆ : 2*(C+2*C+1)*(4*b+2*η) ≤ δ) :
    ∀ᶠ X in atTop, U.Entries e S (A X) (W X) B (2*δ*B) := by
  filter_upwards [reg.pos,U.variance e reg hH zero_lt_one,
    U.remove e reg hH ht hg hn hD hη ha ha' hδ h₁ h₂ h₃,
    U.cross e reg hH hc hD hη hb hb' hδ h₄ h₅]
    with X hw hdiag hremove hcross z s hs E _ L R hR hne hbound
  constructor
  · intro i
    exact ⟨_,hdiag i z,diagonal_cost (U.V_pos i) (hv i) hw.le hs⟩
  intro i j hij
  exact ⟨U.publicOne j,U.publicAll,J,inferInstance,D,η,_,W X,δ,U.product e i j,hD,
    hcross i j hij z,hremove i j z,(fun n _ => U.product_mk e i j n),
    mixed_cost h₆ hδ (Nat.cast_nonneg _) hs⟩

end SarnakK.OrdinaryLaw.AuxiliaryBands
