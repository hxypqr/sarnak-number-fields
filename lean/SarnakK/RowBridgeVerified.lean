module

public import SarnakK.RowBridgeChecks

/-!
# Generate the fitting hypotheses for every pair of entropy words
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {A : RowAnalysis e} {S : EntropySlots K} {b : S.Tuple}
    {lo up : EntropyState e R U} {T : Finset (𝓞 K)} {ε : ℝ}
    (D : RowChecks A S b lo up T ε)

local notation "p₀" => chosenIdeals S.ideals b

include D in
set_option maxHeartbeats 2000000 in
theorem RowChecks.envelope [Nonempty ↥T] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (Q : EntropyPublic lo) (w : EntropyWord up) :
    UniformEnvelope (principalRow T) up.site Q.W (RowCode p₀ w.words) (456 * ε) := by
  have hlog := (add_le_add w.cost (D.alphabet hp)).trans D.records
  have h := A.envelope D.X D.start p₀ (principalRow T) up.site Q.W w.words
    w.nonempty D.injective D.band D.norm_pos D.lower D.upper up.injective D.diameter
    D.band_diameter D.envelope_pos D.variance_pos D.tolerance D.half hlog Q.nonneg Q.bound
    D.first D.second
  exact h.mono (recordCost_small (by positivity) D.envelope_pos.le D.variance_pos D.tail
    D.variance D.price)

include D in
set_option maxHeartbeats 2000000 in
theorem RowChecks.scale (hp : Pairwise (fun i j => IsCoprime (S.ideals i) (S.ideals j)))
    (a : EntropyWord lo) :
    ∃ r : RowScale p₀ (principalRow T) lo.cap (Fintype.card up.V),
      r.price (Fintype.card (↥a.words × ↥a.words)) (Fintype.card lo.V) ≤ 36000 * A.C * ε := by
  let _ := a.nonempty.to_subtype
  have hr := D.ratio.trans (mul_le_of_le_one_left D.positive.le
    (D.small.trans (by norm_num : (1 : ℝ)/8 ≤ 1)))
  have hl : 0 ≤ D.Z := (mul_nonneg (by norm_num) D.norm_pos.le).trans D.right
  have hupper (s : S.S) (i : S.I s (b s)) :
      (Ideal.absNorm (p₀ ⟨s,i⟩) : ℝ) ≤ 2 * S.x s (b s) := by
    rw [← ideal_quotient_card]
    exact S.upper s (b s) i
  exact price_of_norms A.count A.count_ge (chosenIdeals_coprime S.ideals hp b)
    Fintype.card_pos D.size D.cutoff D.thick D.εpos D.small lo.cap_nonneg D.positive hl
    D.high (fun i => (D.upper i).trans D.right) (fun s => 2 * S.x s (b s)) hupper
    ((S.rowRatio_rest b).trans hr) ((S.rowRatio_clip b).trans D.ratio) D.top
    ↥a.words (by rw [Fintype.card_coe]; exact a.cost) (Fintype.card up.V) D.charge

variable {H G : EntropyHistory e R U}
    {F : EntropyLayout H G} {i : H.Index} {j : F.slots.Tuple}
    {η ξ ζ : ℝ} {V : EntropySlice (H.state i) ξ}
    {W : EntropySlice (G.state (F.suffix.join (i,F.index j))) ζ}
    {Q : EntropyPublic V.state} [∀ t, Fintype (𝓞 K ⧸ principalRow T t)]

set_option maxHeartbeats 2000000 in
theorem RowChecks.rows (s : RowChecks A F.slots j V.state W.state T ε)
    (hp : Pairwise (fun k l => IsCoprime (F.slots.ideals k) (F.slots.ideals l)))
    (hs : ∀ l, IsCoprime Q.q (chosenIdeals F.slots.ideals j l))
    (ht : ∀ l, IsCoprime Q.q (principalRow T l))
    (hc : ∀ l t, IsCoprime (chosenIdeals F.slots.ideals j l) (principalRow T t))
    (h₁ : ∀ d, RowLink e W.state.region V.state.region W.state.law V.state.law
      W.state.site V.state.site η (rowModulus (chosenIdeals F.slots.ideals j) d))
    (h₂ : ∀ t, RowLink e W.state.region V.state.region W.state.law V.state.law
      W.state.site V.state.site η (principalRow T t))
    (a : EntropyWord V.state) :
    ∃ B : EntropyRows F i j V W Q T η,
      B.scale.price (Fintype.card (↥a.words × ↥a.words)) (Fintype.card V.state.V) ≤
        36000 * A.C * ε := by
  obtain ⟨r,h⟩ := s.scale hp a
  exact ⟨⟨hs,ht,hc,h₁,h₂,s.separation,r⟩,h⟩

end SarnakK.OrdinaryLaw
