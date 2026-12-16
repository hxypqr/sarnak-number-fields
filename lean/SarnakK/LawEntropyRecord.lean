module

public import SarnakK.LawEntropyObservation

/-!
# Storing the actual prefix observation with its price

Only the terminal dictionary and the selected suffix residues enter
the alphabet. The comparison table pays its own additive error.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A G : EntropyState e R U}

structure EntropyRecord (A G : EntropyState e R U)
    (Q : EntropyPublic A) (T : Finset (𝓞 K)) [∀ j, Fintype (𝓞 K ⧸ principalRow T j)]
    (hN : ∀ j, principalRow T j ≠ ⊥) (δ : ℝ) where
  Code : Type
  [finite : Fintype Code]
  [inhabited : Nonempty Code]
  ε : ℝ
  data : PrefixFitData e G.law T G.site Q.W Q.ne hN Code δ ε

attribute [instance] EntropyRecord.finite EntropyRecord.inhabited

variable {H F : EntropyHistory e R U}
    (D : EntropyLayout H F) (i : H.Index) (b : D.slots.Tuple)
    {η ξ ζ : ℝ} (lo : EntropySlice (H.state i) ξ)
    (up : EntropySlice (F.state (D.suffix.join (i,D.index b))) ζ)
    (Q : EntropyPublic lo.state) {T : Finset (𝓞 K)} [Nonempty ↥T]
    [∀ j, Fintype (𝓞 K ⧸ principalRow T j)] (hN : ∀ j, principalRow T j ≠ ⊥)

local notation "p₀" => chosenIdeals D.slots.ideals b

def EntropySlots.logResidues (X : EntropySlots K) (b : X.Tuple) : ℝ :=
  ∑ l, Real.log (Ideal.absNorm (chosenIdeals X.ideals b l))

set_option maxHeartbeats 3000000 in
theorem EntropyLayout.record (hR : Tendsto R (U : Filter ℕ) atTop)
    (hp : Pairwise (fun j k => IsCoprime (D.slots.ideals j) (D.slots.ideals k)))
    (hP : Pairwise (fun j k => IsCoprime (principalRow T j) (principalRow T k)))
    (B : EntropyRows D i b lo up Q T η)
    (a : EntropyWord lo.state) (w : EntropyWord up.state) {δ β : ℝ}
    (henv : UniformEnvelope (principalRow T) up.state.site Q.W (RowCode p₀ w.words) δ)
    (hprice : B.scale.price (Fintype.card (↥a.words × ↥a.words))
      (Fintype.card lo.state.V) ≤ β) :
    ∃ Z : EntropyRecord lo.state up.state Q T hN δ,
      Real.log (2 * (Fintype.card Z.Code : ℝ)) ≤ up.state.budget + D.slots.logResidues b ∧
      Z.ε ≤ D.rowPrice i b lo up Q hN a w η + β := by
  obtain ⟨Y⟩ := D.fit_data i b lo up Q hN hR hp hP B a w henv
  let _ := w.nonempty.to_subtype
  refine ⟨⟨RowCode p₀ w.words,_,Y⟩,?_,add_le_add le_rfl hprice⟩
  exact (rowCode_log p₀ w.words w.nonempty).trans_le (add_le_add w.cost le_rfl)

end SarnakK.OrdinaryLaw
