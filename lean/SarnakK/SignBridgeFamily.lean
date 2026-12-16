module

public import SarnakK.SignBridgeProduct
public import SarnakK.SignBridgeCrossEnergy
public import SarnakK.SignBridgeDiagonalEnergy
public import SarnakK.SignBridgeGram

/-!
# The four aligned families in the Gram selection

A family fixes the level, alignment, test list and embedding, while
the auxiliary divisor band varies with the candidate. Selection uses
one diagonal variance per band and two removal estimates per pair.
The four families can occupy different aligned boxes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke WeightedDescent
open scoped Classical BigOperators

structure AlignedGram (K α β : Type) [Field K] [NumberField K] [Fintype β] where
  e : Coordinates K
  H : ℕ
  A : Finset (𝓞 K)
  T : Finset (𝓞 K)
  z : ModRing K H
  s : ℝ
  L : EuclideanSpace ℝ (↥(alignedClass H A z) × ↥(cube e H)) →ₗᵢ[ℝ] EuclideanSpace ℝ β
  R : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β
  act : ∀ t, R (L t) = L (weightMap (alignedWeight e H A T z) t)
  S : Set (↥(cube e H) → ℝ)
  nonempty : S.Nonempty
  bounded : ∀ F ∈ S, ∀ x, |F x| ≤ 1
  band : α → 𝓞 K → ↥(cube e H) → ℝ

namespace AlignedGram

variable {K α β : Type} [Field K] [NumberField K] [Fintype β] (C : AlignedGram K α β)

def family (i : α) : Set (EuclideanSpace ℝ β) :=
  {a | ∃ F : 𝓞 K → ↥(cube C.e C.H) → ℝ,
    (∀ n ∈ alignedClass C.H C.A C.z, F n ∈ C.S) ∧
    a = C.R (C.L (alignedVector C.e C.H C.A C.z C.s (C.band i * F)))}

theorem family_nonempty (i : α) : (C.family i).Nonempty := by
  obtain ⟨w,hw⟩ := C.nonempty
  exact ⟨_,fun _ => w,fun _ _ => hw,rfl⟩

def Diagonal (i : α) (V B : ℝ) : Prop :=
  ∃ b, AlignedVariance C.e C.H C.A C.z (markAt C.T) (C.band i) b ∧ V * (C.s^2 * b) ≤ B

theorem diagonal (i : α) {V B : ℝ} (hv : 0 ≤ V) (h : C.Diagonal i V B) :
    ∀ a ∈ C.family i, V * ‖a‖^2 ≤ B := by
  obtain ⟨b,hb,hs⟩ := h
  rintro _ ⟨F,hF,rfl⟩
  exact (mul_le_mul_of_nonneg_left (hb.weighted C.s F
    (fun n hn => C.bounded _ (hF n hn)) C.L C.R C.act) hv).trans hs

def Mixed (i j : α) (δ : ℝ) : Prop :=
  ∃ (q p : Ideal (𝓞 K)) (J : Type) (_ : Fintype J)
    (D : J → ↥(cube C.e C.H) → ℂ) (η E W ε : ℝ)
    (r : 𝓞 K ⧸ p → ↥(cube C.e C.H) → ℂ),
    WordNet C.S D η ∧
    CrossRemoval C.e C.H C.A q C.z (C.band i) (C.band j) (fun _ => productWords D) (2*η) E ∧
    AlignedRemoval C.e C.H C.T C.A p C.z r (fun _ => productWords D) (2*η) W ε ∧
    (∀ n ∈ alignedClass C.H C.A C.z, ∀ x,
      r (Ideal.Quotient.mk p n) x = ((C.band i n x * C.band j n x : ℝ) : ℂ)) ∧
    C.s^2 * (ε * (C.A.card + W) + E) ≤ δ

theorem mixed (i j : α) {δ : ℝ} (h : C.Mixed i j δ) :
    ∀ a ∈ C.family i, ∀ b ∈ C.family j, |inner ℝ a b| ≤ δ := by
  obtain ⟨q,p,J,_,D,η,E,W,ε,r,hd,hc,hw,hr,hs⟩ := h
  rintro _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
  let φ := fun n x => ((F n x * G n x : ℝ) : ℂ)
  have hφ (n : 𝓞 K) (hn : n ∈ alignedClass C.H C.A C.z) :
      ∃ k, ∀ x, ‖φ n x - productWords D k x‖ ≤ 2 * η :=
    hd.product (hF n hn) (hG n hn) (C.bounded _ (hG n hn))
  exact (hc.weighted hw hr C.s F G φ hφ hφ (fun _ _ _ => rfl) C.L C.R C.act).trans hs

theorem gram (U : Fin 4 → AlignedGram K α β)
    (s : Finset α) (X : EuclideanSpace ℝ β) (w : α → ℝ) (V : Fin 4 → α → ℝ)
    {B δ L M F τ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hV : ∀ a, ∀ i ∈ s, 0 ≤ V a i)
    (hv : ∀ a, ∀ i ∈ s, w i ≤ L * V a i) (hm : ∀ a, ∑ i ∈ s, V a i ≤ M)
    (hf : ‖X‖^2 ≤ F)
    (hd : ∀ a, ∀ i ∈ s, (U a).Diagonal i (V a i) B)
    (ho : ∀ a, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (U a).Mixed i j δ)
    (hb : 4 * (L * ((B + δ * M) * F)) < (∑ i ∈ s, w i) * τ^2) :
    GramBounds s (fun a => (U a).family) X τ := by
  exact ⟨w,V,B,δ,L,M,F,hB,hδ,hL,hτ,hw,hV,hv,hm,hf,
    fun a => (U a).family_nonempty,
    fun a i hi => (U a).diagonal i (hV a i hi) (hd a i hi),
    fun a i hi j hj hij => (U a).mixed i j (ho a i hi j hj hij),hb⟩

end AlignedGram
end SarnakK.OrdinaryLaw
