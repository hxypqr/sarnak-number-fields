module

public import SarnakK.LawEntropyPublic
public import SarnakK.RowBridgeStage

/-!
# From a pair of history words to a prefix observation

The anchor is the selected terminal word on the small cube. Its cost
in the row estimate is the same error as in the entropy iteration.
The lower words are used as competitors on the actual divided rows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {H G : EntropyHistory e R U}
    (D : EntropyLayout H G) (i : H.Index) (b : D.slots.Tuple)
    {η ξ ζ : ℝ} (lo : EntropySlice (H.state i) ξ)
    (up : EntropySlice (G.state (D.suffix.join (i,D.index b))) ζ)
    (Q : EntropyPublic lo.state)
    {T : Finset (𝓞 K)} [Nonempty ↥T] [∀ j, Fintype (𝓞 K ⧸ principalRow T j)]
    (hN : ∀ j, principalRow T j ≠ ⊥)

local notation "p₀" => chosenIdeals D.slots.ideals b

def EntropyLayout.rowPrice (a : EntropyWord lo.state) (w : EntropyWord up.state) (η : ℝ) : ℝ :=
  rowWordCost e lo.state.law Q.ne p₀ (principalRow T)
    (fun l => D.slots.ne (chooseLabel b l)) hN Q.W lo.state.site a.pick η w.error

structure EntropyRows (D : EntropyLayout H G) (i : H.Index) (b : D.slots.Tuple)
    (lo : EntropySlice (H.state i) ξ)
    (up : EntropySlice (G.state (D.suffix.join (i,D.index b))) ζ)
    (Q : EntropyPublic lo.state) (T : Finset (𝓞 K)) [∀ j, Fintype (𝓞 K ⧸ principalRow T j)]
    (η : ℝ) where
  public_suffix : ∀ j, IsCoprime Q.q (chosenIdeals D.slots.ideals b j)
  public_top : ∀ j, IsCoprime Q.q (principalRow T j)
  disjoint : ∀ l j, IsCoprime (chosenIdeals D.slots.ideals b l) (principalRow T j)
  composite : ∀ d, RowLink e up.state.region lo.state.region up.state.law lo.state.law
    up.state.site lo.state.site η (rowModulus (chosenIdeals D.slots.ideals b) d)
  prime : ∀ j, RowLink e up.state.region lo.state.region up.state.law lo.state.law
    up.state.site lo.state.site η (principalRow T j)
  separate : RowSeparation (chosenIdeals D.slots.ideals b) (principalRow T) up.state.site
  scale : RowScale (chosenIdeals D.slots.ideals b) (principalRow T) lo.state.cap
    (Fintype.card up.state.V)

set_option maxHeartbeats 5000000 in
theorem EntropyLayout.fit_data (hR : Tendsto R (U : Filter ℕ) atTop)
    (hp : Pairwise (fun j k => IsCoprime (D.slots.ideals j) (D.slots.ideals k)))
    (hP : Pairwise (fun j k => IsCoprime (principalRow T j) (principalRow T k)))
    (B : EntropyRows D i b lo up Q T η)
    (a : EntropyWord lo.state) (w : EntropyWord up.state) {δ : ℝ}
    (henv : UniformEnvelope (principalRow T) up.state.site Q.W (RowCode p₀ w.words) δ) :
    Nonempty (PrefixFitData e up.state.law T up.state.site Q.W Q.ne hN (RowCode p₀ w.words) δ
      (D.rowPrice i b lo up Q hN a w η +
        B.scale.price (Fintype.card (↥a.words × ↥a.words)) (Fintype.card lo.state.V))) := by
  let _ := quotientAlphabet Q.ne
  let hn := fun l => D.slots.ne (chooseLabel b l)
  have hj := chosenIdeals_coprime D.slots.ideals hp b
  have h := up.state.sampled.fit_stage Q.ne p₀ hn hN Q.W a.words a.pick a.mem
    B.composite B.prime w.words w.pick w.mem up.state.bounded up.state.boundary hR up.state.positive
    (up.state.sampled.stationary up.state.bounded up.state.boundary hR) lo.state.sampled lo.state.bounded
    B.public_suffix B.public_top hj hP B.disjoint Q.nonneg Q.invariant up.state.injective
    a.measurable w.measurable a.nonempty a.bound w.bound Q.bound Q.mean B.separate B.scale henv
  have he := D.anchor_error i b Q.W Q.same B.public_suffix hp up w
    (row_period_ne Q.ne hn B.public_suffix hj)
  dsimp only at h
  rw [he] at h
  exact h

end SarnakK.OrdinaryLaw
