module

public import SarnakK.RowSignClose

/-!
# Passing from rational-prime colours to actual labelled points
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {I P : Finset (𝓞 K)}

variable {Q C : ℝ}
local notation "dK" => Module.finrank ℚ K

def primeColour (i : ↥P) : ℕ := rationalBelow i.val

theorem Band.label_count (b : Band e P Q C)
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (S : Finset ↥P) :
    S.card ≤ (Finset.univ.image fun i : ↥S => rationalBelow i.val.val).card * dK := by
  let X := S.image Subtype.val
  let Y := Finset.univ.image fun i : ↥S => rationalBelow i.val.val
  let F (n : ℕ) := P.filter fun p => rationalBelow p = n
  have hs : X ⊆ Y.biUnion F := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr
      ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩,Finset.mem_filter.mpr ⟨i.property,rfl⟩⟩
  have hy (n : ℕ) (hn : n ∈ Y) : (F n).card ≤ dK := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact rational_fibre_bound P b.prime hi i.val.property
  rw [← Finset.card_image_of_injective S (f := Subtype.val) Subtype.val_injective]
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ hy)

theorem Band.column_count (b : Band e P Q C)
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (S : Finset (↥I × ↥P)) (F : ↥P → Finset ↥I)
    (h : ∀ i ∈ S, i.1 ∈ F i.2) {W : ℕ} (hw : ∀ p, (F p).card ≤ W) :
    S.card ≤ (Finset.univ.image fun i : ↥S => rationalBelow i.val.2.val).card * dK * W := by
  let Y := S.image Prod.snd
  let u (p : ↥P) := (F p).image fun i => (i,p)
  have hs : S ⊆ Y.biUnion u := fun i hi =>
    Finset.mem_biUnion.mpr ⟨i.2,Finset.mem_image_of_mem Prod.snd hi,
      Finset.mem_image.mpr ⟨i.1,h i hi,rfl⟩⟩
  have hc := b.label_count hi Y
  have he : (Finset.univ.image fun i : ↥Y => rationalBelow i.val.val) ⊆
      Finset.univ.image fun i : ↥S => rationalBelow i.val.2.val := by
    intro n hn
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp p.property
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,congrArg primeColour he⟩
  exact (Finset.card_le_card hs).trans
    ((Finset.card_biUnion_le_card_mul Y u W (fun p _ => Finset.card_image_le.trans (hw p))).trans
      (Nat.mul_le_mul_right W (hc.trans (Nat.mul_le_mul_right _ (Finset.card_le_card he)))))

end SarnakK.SimLift
