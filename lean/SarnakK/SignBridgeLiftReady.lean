module

public import SarnakK.SignBridgeLiftFans
public import SarnakK.SignBridgeLiftPick
public import SarnakK.SignBridgeLiftMembers

/-!
# Transport witnesses at positive entries of the two kernels
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

variable {χ : P → ℕ} {R : ℕ → Point ↥I P → Point ↥I P → Prop}
    {L : Point ↥I P → Point ↥I P → Prop} {W k J m r j b d : ℕ} {c : P}
    {X : ↥I → Finset ℕ} {σ t₀ t β C ε δ : ℝ}
    {U V' : Finset ↥S} {Z : ℕ → Finset ↥S}

def markedAt (hs : S ⊆ I) (c : P) (x : ↥S) := markPoint c (put hs x)

theorem Frame.positive_edge (h : Frame G χ R L W k J) (hs : S ⊆ I)
    {D : CoverList R r k m} {a : ℝ} (ht : 2*k ≤ j) (ha : 0 ≤ a)
    (hsmall : (j:ℝ) ≤ (2*a)*r) (x y : ↥S)
    (hxy : 0 < labelsOn (retained G χ X D j a c) projected S x y) :
    ∃ M, transportReady (markedAt hs c) (steps R) r a x y M := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp hxy
  obtain ⟨he,hx,hy⟩ := Finset.mem_filter.mp he
  obtain ⟨hg,_,_,h₁,h₂⟩ := retained_mem he
  refine ⟨matching G e,h.transport hg ht ha hsmall h₁ h₂ ?_ ?_⟩
  · exact Prod.ext (Subtype.ext hx.symm) rfl
  exact Prod.ext (Subtype.ext hy.symm) rfl

theorem Frame.positive_reverse (h : Frame G χ R L W k J) (hs : S ⊆ I)
    {D : CoverList R r k m} {a : ℝ} (ht : 2*k ≤ j) (ha : 0 ≤ a)
    (hsmall : (j:ℝ) ≤ (2*a)*r) (x y : ↥S)
    (hxy : 0 < labelKernel (retained G χ X D j a c) projected S M N x y) :
    ∃ M, transportReady (markedAt hs c) (steps R) r a y x M := by
  rw [labelKernel_symm _ _ _ h.toSimple.retained.symmetric] at hxy
  apply h.positive_edge (D := D) (X := X) hs ht ha hsmall
  by_contra! hz
  rw [labelKernel,Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hxy
  exact lt_irrefl _ hxy

theorem regular_seed {V : Type} [Fintype V] {R : ℕ → Point V P → Point V P → Prop}
    {D : CoverList R r k m} {T : Finset V} {s : ℝ} {x : V}
    (hx : x ∈ regularSeeds D s T c) : x ∈ T ∧ large R s (x,c) :=
  Finset.mem_filter.mp (Finset.mem_filter.mp hx).1

theorem initial_storage (hs : S ⊆ I) {D : CoverList R r k m} (hM : 0 < M) (hU :
    σ*M ≤ (regularSeeds D (σ*Fintype.card P) (U.image (put hs)) c).card) :
    ∃ A ⊆ U, σ ≤ mass (1/M) A ∧ ∀ x ∈ A, stored (cluster (markedAt hs c) (steps R))
      0 (σ*Fintype.card P) x := by
  let T := regularSeeds D (σ*Fintype.card P) (U.image (put hs)) c
  let A := U.filter fun x => put hs x ∈ T
  have ht : T ⊆ A.image (put hs) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (regular_seed hx).1
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  refine ⟨A,Finset.filter_subset _ _,?_,?_⟩
  · rw [mass,one_div,inv_mul_eq_div,le_div_iff₀ hM]
    exact hU.trans (Nat.cast_le.mpr ((Finset.card_le_card ht).trans Finset.card_image_le))
  intro x hx
  obtain ⟨B,hx,hb,hsize⟩ := (regular_seed (Finset.mem_filter.mp hx).2).2
  exact ⟨0,le_rfl,B,⟨hx,hb⟩,hsize⟩

end SarnakK.SimLift
