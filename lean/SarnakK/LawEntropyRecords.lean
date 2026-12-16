module

public import SarnakK.LawEntropyTop

/-!
# The common top box and all prefix observations

For each prefix and candidate suffix the geometric input consists of
the row links, separation and concentration scale. The bounds on the
envelope and the price need only hold at the dictionary budgets.
No intermediate words or fitted records are assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {n : ℕ} (H : EntropySchedule e R U n)

omit [NumberField K] in
theorem EntropySlots.law (A : EntropySlots K) : (∑ j, A.prob j) = 1 ∧ ∀ j, 0 ≤ A.prob j :=
  tupleWeight_law A.x A.norm_pos fun s => (A.mass_pos s).trans_le (A.mass_le s)

attribute [local instance] EntropyBands.box

set_option maxHeartbeats 7000000 in
theorem EntropySchedule.observations (hR : Tendsto R (U : Filter ℕ) atTop)
    {A₀ : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A₀)
    {E : ℝ} (h : ∃ g : EntropyWord A₀, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A₀) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    {η ξ ζ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
    (lo : ∀ i, EntropySlice ((H.history m).state i) ξ)
    (up : ∀ i, EntropySlice ((H.history n).state i) ζ)
    (pub : ∀ j : C.slots.Tuple, D.slots.Tuple → EntropyPublic (lo (C.baseIndex j)).state)
    (F : EntropyBands K D.slots.Tuple)
    (hc : ∀ j i, IsCoprime ((lo j).state.q) (D.slots.ideals i))
    (hC : ∀ j (i : ↥F.pool), IsCoprime ((lo j).state.q) i.val)
    (hp : Pairwise (fun i j => IsCoprime (D.slots.ideals i) (D.slots.ideals j)))
    (hsmall : ∑ s, (D.slots.v s)⁻¹ ≤ 1/12)
    {d : ℝ} (hd : ∀ i : ↥F.pool, bandAtom D.slots.prob F.label i * Ideal.absNorm i.val ≤ d)
    {δ β : ℝ}
    (hEnv : ∀ j b, let V := (up (D.suffix.join (C.baseIndex j,D.index b))).state
      ∀ w : EntropyWord V, UniformEnvelope (principalRow (F.T b)) V.site (pub j b).W
        (RowCode (chosenIdeals D.slots.ideals b) w.words) δ)
    (hPrice : ∀ j b, ∀ a : EntropyWord (lo (C.baseIndex j)).state,
      ∃ B : EntropyRows D (C.baseIndex j) b (lo (C.baseIndex j))
        (up (D.suffix.join (C.baseIndex j,D.index b))) (pub j b) (F.T b) η,
      B.scale.price (Fintype.card (↥a.words × ↥a.words))
        (Fintype.card (lo (C.baseIndex j)).state.V) ≤ β) :
    ∃ b, ∃ Z : ∀ j, EntropyRecord (lo (C.baseIndex j)).state
      (up (D.suffix.join (C.baseIndex j,D.index b))).state (pub j b) (F.T b) (F.nonzero b) δ,
      (∀ j, Real.log (2 * (Fintype.card (Z j).Code : ℝ)) ≤
        (up (D.suffix.join (C.baseIndex j,D.index b))).state.budget + D.slots.logResidues b) ∧
      ∑ j, C.slots.prob j * (δ + (Z j).ε) ≤
        mixedCost η (12 * ∑ s, (D.slots.v s)⁻¹) d
          (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) + (δ + β) := by
  let _ : ∀ i : ↥F.pool, Fintype (𝓞 K ⧸ i.val) := F.alphabet
  obtain ⟨b,a,w,he⟩ := H.public_rows hR h0 h m hm C D hη hξ hζ lo up pub
    (fun i : ↥F.pool => i.val) F.ne hc hC hp F.pair hsmall F.label hd
  let cost (j : C.slots.Tuple) :=
    D.rowPrice (C.baseIndex j) b (lo (C.baseIndex j))
      (up (D.suffix.join (C.baseIndex j,D.index b))) (pub j b) (F.nonzero b) (a j) (w j) η
  choose B hB using fun j => hPrice j b (a j)
  choose Z hz using fun j => D.record (C.baseIndex j) b (lo (C.baseIndex j))
    (up (D.suffix.join (C.baseIndex j,D.index b))) (pub j b) (F.nonzero b)
    hR hp (F.coprime b) (B j) (a j) (w j) (hEnv j b (w j)) (hB j)
  refine ⟨b,Z,fun j => (hz j).1,?_⟩
  have hle (j : C.slots.Tuple) : δ + (Z j).ε ≤ cost j + (δ + β) := by
    have hj : (Z j).ε ≤ cost j + β := (hz j).2
    linarith only [hj]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j)
    (C.slots.law.2 j)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,C.slots.law.1,one_mul]
  exact add_le_add he le_rfl

end SarnakK.OrdinaryLaw
