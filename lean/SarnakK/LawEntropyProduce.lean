module

public import SarnakK.LawEntropyBuild

/-!
# A prefix recovery stage starting from the seed

Every candidate suffix has a scale, a dyadic upper cube for each
prefix and a set of top primes. The actual scale is selected inside
the proof. The inputs to the row tests are geometric conditions and
price bounds uniform over words at the appropriate dictionary budgets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw Hecke PrimeTransfer Frequency
open scoped Classical BigOperators

attribute [local instance] EntropyBands.box

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {P : BallSupply K} {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    {n : ℕ} (H : EntropySchedule e R U n) (L : UpperBox e Ω R U P)
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 10000000 in
theorem EntropySchedule.produce_stage (hR : Tendsto R (U : Filter ℕ) atTop)
    {A : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A)
    {E : ℝ} (h : ∃ g : EntropyWord A, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    (F : PrefixFrame C.slots.ideals r) (hC : C.Resolves)
    (hq : F.c ≤ A.q) (hw : ∀ x, F.W (Ideal.Quotient.mk F.c x) = A.value x)
    {η ξ ζ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
    (lo : ∀ i, EntropySlice ((H.history m).state i) ξ)
    (up : ∀ i, EntropySlice ((H.history n).state i) ζ)
    (Y : EntropyBands K D.slots.Tuple)
    (hc : ∀ j i, IsCoprime ((lo j).state.q) (D.slots.ideals i))
    (ht : ∀ j (i : ↥Y.pool), IsCoprime ((lo j).state.q) i.val)
    (hp : Pairwise (fun i j => IsCoprime (D.slots.ideals i) (D.slots.ideals j)))
    (hsmall : ∑ s, (D.slots.v s)⁻¹ ≤ 1/12)
    {d : ℝ} (hd : ∀ i : ↥Y.pool, bandAtom D.slots.prob Y.label i * Ideal.absNorm i.val ≤ d)
    (N : D.slots.Tuple → ℕ) (k : C.slots.Tuple → ℕ) (side : C.slots.Tuple → D.slots.Tuple → ℕ)
    (hT : ∀ b, Y.T b = P.T (N b))
    (hChart : ∀ j b, EntropyChart L (up (D.suffix.join (C.baseIndex j,D.index b))).state
      (N b) (k j) (side j b))
    {M c t H₀ ε : ℝ} {W : D.slots.Tuple → ℝ}
    (hGeometry : ∀ b, EntropyGeometry L C.slots F (N b) k (fun j => side j b) M c t H₀ (W b) ε)
    (hBudget : ∀ j b, Real.log (Ideal.absNorm F.c) +
      ((up (D.suffix.join (C.baseIndex j,D.index b))).state.budget + D.slots.logResidues b) ≤
        t * prefixRoom H₀ ((N b : ℝ)^dK) (W b))
    {δ β : ℝ} (hδ : 0 ≤ δ)
    (hEnv : ∀ j b, let V := (up (D.suffix.join (C.baseIndex j,D.index b))).state
      ∀ w : EntropyWord V, UniformEnvelope (principalRow (Y.T b)) V.site
        (F.publicWeight (side j b) j) (RowCode (chosenIdeals D.slots.ideals b) w.words) δ)
    (hPrice : ∀ j b, ∀ a : EntropyWord (lo (C.baseIndex j)).state,
      ∃ Z : EntropyRows D (C.baseIndex j) b (lo (C.baseIndex j))
        (up (D.suffix.join (C.baseIndex j,D.index b)))
        (C.alignedPublic F hC hq hw lo j (side j b)) (Y.T b) η,
      Z.scale.price (Fintype.card (↥a.words × ↥a.words))
        (Fintype.card (lo (C.baseIndex j)).state.V) ≤ β)
    (hError : mixedCost η (12 * ∑ s, (D.slots.v s)⁻¹) d
      (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) + (δ + β) ≤ ε) :
    ∃ b, ∃ Z : PrefixStage L (N b), Z.Control c t H₀ (W b) ε := by
  let pub := fun j b => C.alignedPublic F hC hq hw lo j (side j b)
  obtain ⟨b,Z,hcost,hrow⟩ := H.observations hR h0 h m hm C D hη hξ hζ lo up pub Y
    hc ht hp hsmall hd hEnv hPrice
  refine ⟨b,?_⟩
  exact C.build_stage L F hC hq hw lo hR (hGeometry b) _ (fun j => hChart j b)
    (hT b) hδ Z hcost (fun j => hBudget j b) (hrow.trans hError)

end SarnakK.OrdinaryLaw
