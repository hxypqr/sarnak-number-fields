module

public import SarnakK.PrimeRegion

/-!
# Recovering prime elements along a positive walk

The ordered pair of labels is recovered separately at every step.
The discrepancy bound is simultaneous over all complex embeddings.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open SarnakK.RobustSet
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K] {A P S : Finset (𝓞 K)}
    {X : Type} [Fintype X] (v : ↥A × ↥P → X → ℂ)

theorem positive_prime_step (m : X → 𝓞 K) {Q h τ : ℝ}
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hz : ∀ i ∈ A, ∀ φ : K →+* ℂ, 2 * Q * h < ‖φ (i : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    {D : Finset ↥S} {x y : ↥S}
    (he : 0 < labelsWithin (primeEdges v τ) (fun a => a.1.val) S D x y) :
    x ∈ D ∧ y ∈ D ∧ x ≠ y ∧ ∃ (i k : ↥A) (p q : ↥P),
      i.val = x.val ∧ k.val = y.val ∧ ((i,q),(k,p)) ∈ primeEdges v τ ∧
      rationalBelow q.val ≠ rationalBelow p.val ∧ τ ≤ ‖plain v ((i,q),(k,p))‖ ∧
      ∀ φ : K →+* ℂ, ‖φ ((p.val * x.val : 𝓞 K) : K) -
        φ ((q.val * y.val : 𝓞 K) : K)‖ ≤ 2 * Q * h := by
  unfold labelsWithin at he
  split at he
  · rename_i hxy
    obtain ⟨⟨i,q⟩,⟨k,p⟩,he',hi,hk⟩ :=
      (edgeCount_pos (primeEdges v τ) (fun a => a.1.val) x.val y.val).mp he
    obtain ⟨hne,_,hcolour,hplain,hgeo⟩ := primeEdges_geometry v m hp hz hs he'
    change i.val = x.val at hi
    change k.val = y.val at hk
    refine ⟨hxy.1,hxy.2,?_,i,k,p,q,hi,hk,he',hcolour,hplain,?_⟩
    · exact fun h' => hne (hi.trans ((congrArg Subtype.val h').trans hk.symm))
    · rw [← hi, ← hk]
      exact hgeo
  · exact False.elim (Nat.lt_irrefl 0 he)

omit [NumberField K] in
theorem region_prime_walk {τ L σ t₀ t β : ℝ} (hL : 0 < L) (hN : 0 < (P.card : ℝ))
    (hb : 0 < β) {U W : Finset ↥S} {Z : ℕ → Finset ↥S}
    (h : LiftRegion (1 / L) σ t₀ t β
      (onSet (labelKernel (primeEdges v τ) (fun a => a.1.val) S L P.card) (Z 4)) U W Z)
    (B : Finset ↥S) (hB : B ⊆ U) (D : Finset ↥S) (hD : D ⊆ U)
    (h₁ : σ ≤ mass (1 / L) B) (h₂ : σ ≤ mass (1 / L) D) :
    ∃ p : ℕ → ↥S, p 0 ∈ B ∧ p 4 ∈ D ∧ ∀ i < 4,
      0 < labelsWithin (primeEdges v τ) (fun a => a.1.val) S (Z 4) (p i) (p (i + 1)) := by
  have hc := region_walks (primeEdges v τ) (fun a => a.1.val) S hL hN h B hB D hD h₁ h₂
  exact (walkCount_pos_iff _ B D 4).mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hc))

end SarnakK.Overlap
