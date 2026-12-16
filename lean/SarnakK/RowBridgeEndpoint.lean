module

public import SarnakK.RowBridgeFit
public import SarnakK.TraceEndpoint

/-!
# Ordinary recovery from approximate sliding words

The small dictionary need only fit one cube at a time in mean
square. In particular no observation on the entire stationary orbit
has to be constructed, and the words need not be consistent under
translation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

variable (Z : BlockFit L) (G : SignEnvelope L W)

def BlockFit.cost (G : SignEnvelope L W) (M : ℝ) : ℕ → ℕ → Y → ℝ
  | 0, n => Z.tileCost M n
  | c+1, n => projectedCost (L.law (Z.D.P n)) (G.H c (Z.D.P n))

set_option maxHeartbeats 1400000 in
def BlockFit.estimates (M : ℝ) (hR : Tendsto R (U : Filter ℕ) atTop) (hm : 0 ≤ M)
    (he : ∀ p, FieldExterior (L.law p : Measure Y)) : WordEstimates L W M where
  D := Z.D.enlarge e M
  pick := tilePick Z.D e M Z.pick
  cost := Z.cost G M
  finite c n := by
    cases c with
    | zero => exact (Z.tileCost_mean hR M n).1
    | succ c => exact projectedCost_integrable _ _ (sample_mass_positive L Z.D hR n)
  nonneg c n y := by
    cases c with
    | zero => exact Z.tileCost_nonneg M n y
    | succ c => exact projectedCost_nonneg _ _ y
  small c := by
    cases c with
    | zero => exact Z.tileCost_small hR M
    | succ c =>
      refine ((G.small c).comp Z.D.large).congr' (Eventually.of_forall fun n => ?_)
      exact (projectedCost_mean (L.law (Z.D.P n)) (G.H c (Z.D.P n))
        (Eventually.of_forall (G.nonneg _ _))).symm
  fit := Z.word_control hR hm
  test c n := G.word_bound (Z.D.enlarge e M) he c n

end SarnakK.OrdinaryLaw
