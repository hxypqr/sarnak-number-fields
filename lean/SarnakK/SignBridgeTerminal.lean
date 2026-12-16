module

public import SarnakK.SignBridgeHeight
public import SarnakK.SignBridgePairScale
public import SarnakK.SignBridgeFrameRoute
public import SarnakK.RowSignEnvironment
public import SarnakK.RaisingBridgeSource

/-!
# Arithmetic realization of all paired sign routes

The energy bound is fixed before choosing the descent length. Width,
number of cuts and cost are then bounded on that finite sequence.
The prime supply is narrowed for both return maps before fixing any
candidate range. No marked-correlation hypothesis is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L : ℝ}

set_option maxHeartbeats 2400000 in
theorem cut_routes (model : CutModel e S) (hr : RealWords S) (apx : BandApproximation e S)
    (hm : MitsuiBalls K) (Q : BallSupply K) (hL : 1 < L) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (j d : ℕ) (c B b : ℝ) (U : BallSupply K),
      0 < c ∧ 0 < B ∧ 0 < b ∧ ∀ D : ℕ, 1 < D →
    ∀ᶠ P : ℕ in atTop, ∃ Z : GramBoxes e P d,
    ∀ V : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
    (∀ a i, (V a).P i = U.T (2^(i.val-gramShift P a))) →
    ∀ᶠ X : ℝ in atTop, Routes Z V X b (paddedSide P) S L ((P:ℝ)*X / paddedSide P)
      (LongScore e (clipped S j) (Q.T P) P (2^bandIndex P)
        (P*(2^bandIndex P*X)) (2*(2*L)) c ε) M ε B m := by
  have h₂ : 1 < 2*L := by linarith
  obtain ⟨M₀,hM₀,henv⟩ := cut_environment e Q h₂
  refine ⟨M₀,hM₀,?_⟩
  intro M hM m ε he
  have hp := hM₀.trans_le hM
  obtain ⟨a,ha,ha₂,hw⟩ := return_margin (show L < 2*L by linarith) m
  obtain ⟨U,_,hn⟩ := Q.narrow hm ha
  obtain ⟨q,hq,hall⟩ := prepare_all model apx U hL ha ha₂ hn m
  let k := 2*dK+2*dK
  let k' := returnCuts K k m
  let B := residualCost q (openingCost e M) m
  have hop := opening_pos e hp
  have hB : 0 < B := by unfold B residualCost; positivity
  obtain ⟨d,b,hb,hbase⟩ := henv hM model hr U k' hB he
  obtain ⟨c,hc,hacc⟩ := height_accepts model Q h₂ hB hp he
  refine ⟨k'+2*dK,d,c,B,b,U,hc,hB,hb,?_⟩
  intro D hD
  filter_upwards [hbase D hD,hall D k hop he,eventually_gt_atTop (0:ℕ)]
    with P hZ hready hp'
  obtain ⟨Z,hZ⟩ := hZ
  refine ⟨Z,?_⟩
  intro V hv
  have hh := hp'.trans_le (paddedSide_ge P)
  have hH : 0 < 2^bandIndex P*paddedSide P := by positivity
  filter_upwards [hZ V hv,hacc hp',(top_clock hp').eventually hready,
    (top_clock hp').eventually (eventually_gt_atTop 0)] with X henv' hl hready' hy
  obtain ⟨Ω,F,ws,W,hframe⟩ := henv'
  have hs := cells_mono (e := e) (h := paddedSide P) (zero_lt_one.trans hL)
    (show L ≤ 2*L by linarith) hy
  refine ⟨Ω,F,hs.trans ws.initial,ws.contained,ws.cost,W,?_⟩
  intro i
  obtain ⟨r,⟨f⟩⟩ := hframe i
  exact f.route ws (hready' i r) hL ha hy hw hop hq hh hH r.larger (hl ws)

end SarnakK.WeightedDescent.Harmonic
