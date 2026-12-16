module

public import SarnakK.LawEntropyProduce
public import SarnakK.PrefixBridgeEntropy
public import SarnakK.RowBridgeRoom

/-!
# Recovery under numerical row bounds

The actual lower and upper windows supply the row links and chart.
The label and top-prime checks pay for the envelope, the price of
fitting the lower word and the cost of storing the suffix.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw Hecke PrimeTransfer Frequency RecordFit
open scoped Classical BigOperators

attribute [local instance] EntropyBands.box

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {P : BallSupply K} {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    {n : ℕ} (H : EntropySchedule e R U n) (L : UpperBox e Ω R U P)
local notation "dK" => Module.finrank ℚ K


theorem EntropySlice.prefix_chart (hR : Tendsto R (U : Filter ℕ) atTop)
    {A : EntropyState e R U} {ζ : ℝ} (G : EntropySlice A ζ)
    {N k n : ℕ} (hN : 0 < N) (hk : 0 < k)
    (hup : G.inner = L.prefixWindow hR (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hN) hk)
      (s := cube e (2^n)) (by rw [← Finset.card_pos,card_cube]; positivity)) :
    Nonempty (EntropyChart L G.state N k n) := by
  have h : ∃ f : ↥(cube e (2^n)) ≃ G.inner.V, ∀ x, G.inner.site (f x) = x.val := by
    rw [hup]
    exact ⟨Equiv.refl _,fun x => rfl⟩
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨?_,f,hf⟩⟩
  change G.inner.law = _
  rw [hup]
  rfl

set_option maxHeartbeats 10000000 in
theorem EntropySchedule.produce_checked_stage (hR : Tendsto R (U : Filter ℕ) atTop)
    {A : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A)
    {E : ℝ} (h : ∃ g : EntropyWord A, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    (F : PrefixFrame C.slots.ideals r) (hC : C.Resolves)
    (hq : F.c ≤ A.q) (hw : ∀ x, F.W (Ideal.Quotient.mk F.c x) = A.value x)
    {ξ ζ : ℝ} (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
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
    {M c t H₀ ε : ℝ} {W : D.slots.Tuple → ℝ}
    (hGeometry : ∀ b, EntropyGeometry L C.slots F (N b) k (fun j => side j b) M c t H₀ (W b) ε)
    (A' : RowAnalysis e) {σ : ℝ} (hσ : 0 ≤ σ)
    (s : ∀ j b, RowChecks A' D.slots b (lo (C.baseIndex j)).state
      (up (D.suffix.join (C.baseIndex j,D.index b))).state (Y.T b) σ)
    (hY : ∀ j b, (s j b).Y = (N b : ℝ)^dK / 2)
    (hZ : ∀ j b, (s j b).Z ≤ 2 * (N b : ℝ)^dK)
    (hsH : ∀ j b, H₀ ≤ (s j b).H) (hH : 2 ≤ H₀)
    (hgen : ∀ l, ∃ x : 𝓞 K, Ideal.span {x} = D.slots.ideals l)
    (hseed : PrefixSmooth F.c (H₀^3)) (hbase : t * H₀ ≤ H₀^3)
    (h2 : (2 : ℝ)^dK ≤ H₀^3)
    (ht₀ : 2 * (dK : ℝ) * Real.log 4 ≤ t)
    (hcost : Real.log (Ideal.absNorm F.c) ≤ t * (H₀ * Real.log (2*H₀)))
    (hW : ∀ j b, (up (D.suffix.join (C.baseIndex j,D.index b))).state.budget ≤ W b)
    (X : C.slots.Tuple → ℝ) (q : C.slots.Tuple → ℕ)
    (hx : ∀ j, 1 ≤ X j)
    (hlow : ∀ j, (q j : ℝ)^dK ∈ Set.Icc (X j) (2^dK * X j))
    (hside : ∀ j b, ((2^(side j b) : ℕ) : ℝ)^dK ∈
      Set.Icc ((N b : ℝ)^dK * X j) (2^dK * ((N b : ℝ)^dK * X j)))
    (hk : ∀ j, 0 < k j)
    (hlo : ∀ j, (lo (C.baseIndex j)).inner = L.prefixWindow hR
      (Nat.mul_pos (prefixPadding_pos e) (hk j))
      (prefix_centre_nonempty e ((prefixPadding e : ℝ)*q j)))
    (hup : ∀ j b, (up (D.suffix.join (C.baseIndex j,D.index b))).inner =
      L.prefixWindow hR
        (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (hGeometry b).positive) (hk j))
        (s := cube e (2^(side j b))) (by rw [← Finset.card_pos,card_cube]; positivity))
    (hError : mixedCost (prefixRowPrice dK (prefixPadding e)) (12 * ∑ s, (D.slots.v s)⁻¹) d
      (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) +
        (456 * σ + 36000 * A'.C * σ) ≤ ε) :
    ∃ b, ∃ Z : PrefixStage L (N b), Z.Control c t H₀ (W b) ε := by
  let pub := fun j b => C.alignedPublic F hC hq hw lo j (side j b)
  have hη : 0 ≤ prefixRowPrice dK (prefixPadding e) := by unfold prefixRowPrice; positivity
  refine H.produce_stage L hR h0 h m hm C D F hC hq hw hη hξ hζ lo up Y hc ht hp hsmall hd
    N k side hT ?_ hGeometry ?_ (δ := 456 * σ) (β := 36000 * A'.C * σ)
    (by positivity) ?_ ?_ hError
  · intro j b
    exact Classical.choice (EntropySlice.prefix_chart L hR _ (hGeometry b).positive
      (hk j) (hup j b))
  · intro j b
    have hN : 1 ≤ (N b : ℝ) := by exact_mod_cast (hGeometry b).positive
    exact (s j b).room hp (hGeometry b).w_one (hGeometry b).d_one (hGeometry b).h_one
      (one_le_pow₀ hN) ht₀ (hsH j b) (hZ j b) hcost (hW j b)
  · intro j b _ w
    exact (s j b).envelope hp (pub j b) w
  · intro j b a
    have hh : 2 ≤ (s j b).H := by exact_mod_cast hH.trans (hsH j b)
    have hpref := F.period_smooth (fun u => ((hGeometry b).norm u).trans hbase)
    have hsm : PrefixSmooth (pub j b).q (((s j b).H : ℝ)^3) := by
      intro p hp hd
      exact (prefixPublic_smooth hseed hpref h2 (side j b) p hp hd).trans
        (pow_le_pow_left₀ (by linarith only [hH]) (hsH j b) 3)
    exact RowChecks.prefix_rows L (F := D) (hT b) (s j b) (pub j b) hp hR
      (hGeometry b).positive (hk j) (by positivity) (hx j)
      (hlow j).1 (hlow j).2 (hside j b).1 (hside j b).2 hh (hY j b) (hZ j b)
      hsm (fun l => hgen (chooseLabel b l)) (hlo j) (hup j b) a

end SarnakK.OrdinaryLaw
