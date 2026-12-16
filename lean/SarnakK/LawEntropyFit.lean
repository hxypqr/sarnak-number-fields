module

public import SarnakK.LawEntropySelect

/-!
# Choosing the common upper scale from the seed dictionary

This result takes no lower or terminal messages as input. The two
collections of words are constructed on the restricted windows. A
single choice of suffix, hence a single band of top primes, works
with all the prefixes in the final weighted estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K S L : Type} [Field K] [NumberField K]
    [Fintype S] [DecidableEq S] {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] [Fintype L] [DecidableEq L]
    {T : (∀ s, J s) → Type} [∀ b, Fintype (T b)] [∀ b, Nonempty (T b)]
    {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ} {n : ℕ}
    (H : EntropySchedule e R U n)

set_option maxHeartbeats 5000000 in
theorem EntropySchedule.fit_rows (hR : Tendsto R (U : Filter ℕ) atTop)
    {A₀ : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A₀)
    {E : ℝ} (h : ∃ g : EntropyWord A₀, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (D : EntropySuffix (H.history m) (H.history n))
    {η ξ ζ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
    (lo : ∀ i, EntropySlice ((H.history m).state i) ξ)
    (up : ∀ i, EntropySlice ((H.history n).state i) ζ)
    (p : Labels J I → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    [∀ l, Nontrivial (𝓞 K ⧸ p l)] (P : L → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ P l)]
    (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)
    (hc : ∀ j i, IsCoprime ((lo j).state.q) (p i))
    (hC : ∀ j i, IsCoprime ((lo j).state.q) (P i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (x : ∀ s, J s → ℝ) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hMass : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hcell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12)
    (f : ∀ b, T b → L) {δ : ℝ}
    (hδ : ∀ i, bandAtom (tupleWeight I x) f i * Ideal.absNorm (P i) ≤ δ)
    (σ : (∀ s, J s) ≃ D.Index) (hσ : ∀ j, D.prob (σ j) = tupleWeight I x j) :
    ∃ b, ∃ a : ∀ i, EntropyWord (lo i).state,
      ∃ w : ∀ i, EntropyWord (up (D.join (i,σ b))).state,
      ∑ i, (H.history m).prob i *
        rowWordCost e (lo i).state.law (lo i).state.ne (chosenIdeals p b) (fun j => P (f b j))
          (fun j => hn (chooseLabel b j)) (fun j => hN (f b j)) (lo i).state.W
          (lo i).state.site (a i).pick η (w i).error ≤
      mixedCost η (12 * ∑ s, (v s)⁻¹) δ
        (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) := by
  obtain ⟨a,w,ha,hw⟩ := H.two hR h0 h m hm D hξ hζ lo up
  let cost (i : (H.history m).Index) (b : ∀ s, J s) :=
    rowWordCost e (lo i).state.law (lo i).state.ne (chosenIdeals p b) (fun j => P (f b j))
      (fun j => hn (chooseLabel b j)) (fun j => hN (f b j)) (lo i).state.W
      (lo i).state.site (a i).pick η (w i (σ b)).error
  have he (i) : ∑ b, tupleWeight I x b * cost i b ≤
      mixedCost η (12 * ∑ s, (v s)⁻¹) δ
        (∑ b, tupleWeight I x b * (w i (σ b)).error) (a i).error := by
    let A := (lo i).state
    let _ := quotientAlphabet A.ne
    have hs := A.sampled.stationary A.bounded A.boundary hR
    exact A.sampled.mixed_rows p P hs A.positive A.ne hn hN (hc i) (hC i) hp hP
      x v hv hx hMass hl hi hcell hsmall f hδ A.W A.nonneg A.mean A.site (a i).pick
      (a i).measurable (fun y => (a i).bound _ ((a i).mem y)) hη
      (fun b => (w i (σ b)).error)
  obtain ⟨b,hb⟩ := D.choose_mixed σ _ hσ (fun i j => (w i j).error)
    (fun i => (a i).error) cost hη hw ha he
  exact ⟨b,a,fun i => w i (σ b),hb⟩

end SarnakK.OrdinaryLaw
