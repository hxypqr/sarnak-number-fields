module

public import SarnakK.SignBridgeGram
public import SarnakK.SignBridgeModel

/-!
# Using the same index through every subtraction

For each index the two bands, all test lists, and all row models
are given before the Gram selection. Only membership in a controlled
real linear combination is required for each of the three marked
differences. The choice is independent of the tested row and step.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open PrimeTransfer

variable {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]

structure MarkedRows (P : DilationBand ι (EuclideanSpace ℝ β))
    (Q : DilationBand κ (EuclideanSpace ℝ β))
    (M R : EuclideanSpace ℝ β → EuclideanSpace ℝ β) (X : EuclideanSpace ℝ β)
    (D : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β)
    (a : EuclideanSpace ℝ β) (next : EuclideanSpace ℝ β → Prop)
    (long : ℝ → Prop) (ε c : ℝ) (S : Fin 4 → Set (EuclideanSpace ℝ β))
    extends RowModel P Q M R X D a next long ε where
  original : ∃ t, WaveCost (S t) c (D (a - M a))
  left : ∃ t, WaveCost (S t) c (D (P.lower d - R (P.lower d)))
  right : ∃ t, WaveCost (S t) c (D (Q.lower d - M (Q.lower d)))

theorem MarkedRows.select {P : DilationBand ι (EuclideanSpace ℝ β)}
    {Q : DilationBand κ (EuclideanSpace ℝ β)}
    {M R : EuclideanSpace ℝ β → EuclideanSpace ℝ β} {X : EuclideanSpace ℝ β}
    {D : EuclideanSpace ℝ β →+ EuclideanSpace ℝ β}
    {a : EuclideanSpace ℝ β} {next : EuclideanSpace ℝ β → Prop}
    {long : ℝ → Prop} {ε c : ℝ} {S : Fin 4 → Set (EuclideanSpace ℝ β)}
    (h : MarkedRows P Q M R X D a next long ε c S) (hε : 0 < ε)
    (hs : ∀ t, ∀ x, WaveCost (S t) c x → |inner ℝ X x| ≤ ε/2) :
    Nonempty (ConditionalRows P Q M R X D a next long ε) := by
  obtain ⟨i,hi⟩ := h.original
  obtain ⟨j,hj⟩ := h.left
  obtain ⟨k,hk⟩ := h.right
  exact ⟨⟨h.toRowModel,(hs i _ hi).trans (half_lt_self hε).le,hs j _ hj,hs k _ hk⟩⟩

variable {I J : Type} [Fintype I] [Fintype J]

def GramSteps (w f : I × J → ℝ) (S : Set (J → ℂ)) (δ : ℝ) (m : ℕ)
    (ε : ℝ) (long : ℝ → Prop) : Prop :=
  ∃ (α β : Type) (_ : Fintype β),
    let E := EuclideanSpace ℝ β
    ∃ (L : EuclideanSpace ℝ (I × J) →ₗᵢ[ℝ] E) (D : E →+ E)
      (s : Finset α) (F : Fin 4 → α → Set E) (c : ℝ),
    let X := L (weightMap w (unitVector f))
    (∀ t, D (L t) = L (weightMap w t)) ∧
    0 < c ∧ GramBounds s F X ((ε/2)/c) ∧
    ∀ i ∈ s, ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (P : DilationBand ι E) (Q : DilationBand κ E)
      (M R : E → E) (Test : ℕ → E → Prop),
    (∀ (a : I → ℂ) (φ : I → J → ℂ), (∀ j, ‖a j‖ ≤ 1) → (∀ j, φ j ∈ S) →
      Test 0 (L (rowVector a φ))) ∧
    ∀ n < m, ∀ A, Test n A → δ / 2 ≤ score X D A →
      Nonempty (MarkedRows P Q M R X D A (Test (n+1)) long ε c (fun t => F t i))

theorem GramSteps.conditional {w f : I × J → ℝ} {S : Set (J → ℂ)} {δ ε : ℝ}
    {m : ℕ} {long : ℝ → Prop} (h : GramSteps w f S δ m ε long)
    (hε : 0 < ε) : ConditionalSteps w f S δ m ε long := by
  obtain ⟨α,β,fβ,L,D,s,F,c,hD,hc,hg,hcand⟩ := h
  obtain ⟨i,hi,hsel⟩ := hg.select_cost hc hε
  obtain ⟨ι,κ,fι,fκ,P,Q,M,R,Test,ht,hs⟩ := hcand i hi
  refine ⟨β,ι,κ,fβ,fι,fκ,L,D,P,Q,M,R,Test,hD,ht,?_⟩
  intro n hn a h₁ h₂
  obtain ⟨hrow⟩ := hs n hn a h₁ h₂
  exact hrow.select hε hsel

end SarnakK.WeightedDescent
