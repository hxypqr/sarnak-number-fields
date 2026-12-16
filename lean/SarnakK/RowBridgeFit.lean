module

public import SarnakK.RowBridgeTiles

/-!
# Prediction errors of tiled words

Stationarity transfers the square-error estimate to every tile.
The enlarged word is read against the actual CRT mark and the
conditional prediction at every displaced site.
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

variable (Z : BlockFit L)

theorem BlockFit.term_control (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L Z.D n,
    (𝔼 i ∈ cube e (Z.D.P n), blockTerm e (A.T (Z.D.P n)) (L.law (Z.D.P n))
      (Z.D.f n (Z.pick n y)) y i) ≤ Z.penalty n y := by
  filter_upwards [Z.fits n] with y hy
  exact (blockTerm_bound e _ _ _ _ _ (Z.delta_pos n)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hy
      (add_nonneg zero_le_one (inv_nonneg.mpr (Z.delta_pos n).le))) le_rfl)

theorem BlockFit.tiled_control (hR : Tendsto R (U : Filter ℕ) atTop)
    (hm : 0 ≤ M) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L Z.D n,
      (∑ x ∈ centredBox e (M * Z.D.P n), blockTerm e (A.T (Z.D.P n)) (L.law (Z.D.P n))
        ((Z.D.enlarge e M).f n (tilePick Z.D e M Z.pick n y)) y x) /
        (cube e (Z.D.P n)).card ≤ Z.tileCost M n y := by
  let P := Z.D.P n
  let T := A.T P
  let ν : Measure Y := L.law P
  have hs (a : 𝓞 K) :=
    (sample_stationary L Z.D hR n (P • a)).quasiMeasurePreserving.ae (Z.term_control n)
  filter_upwards [(eventually_all_finset (tiles e M)).mpr (fun a _ => hs a)] with y hy
  let f (a i : 𝓞 K) := blockTerm e T ν
    (Z.D.f n (Z.pick n (timedShift e (P • a) y))) (timedShift e (P • a) y) i
  refine le_trans (sum_tiles_le e (codes_positive Z.D n) hm _ f
    (fun a i => blockTerm_nonneg _ _ _ _ _ _) ?_) (Finset.sum_le_sum fun a ha => hy a ha)
  intro x hx
  have ha := tile_address e (codes_positive Z.D n) hm hx
  have he : timedShift e (position e P x) (timedShift e (P • address e P x) y) =
      timedShift e x y := by
    refine Prod.ext rfl ?_
    change shiftState e (position e P x) (shiftState e (P • address e P x) y.2) =
      shiftState e x y.2
    rw [← shiftState_add,tile_reassemble]
  change blockTerm e T ν (tileWord Z.D e M n _) y x = f (address e P x) (position e P x)
  unfold f blockTerm
  rw [tileWord,dite_eq_left ha,he] <;> rfl

set_option maxHeartbeats 1000000 in
theorem BlockFit.word_control (hR : Tendsto R (U : Filter ℕ) atTop)
    (hm : 0 ≤ M) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L (Z.D.enlarge e M) n,
      wordLoss ((Z.D.enlarge e M).frame e 0) n (L.law (Z.D.P n))
        (centredBox e (M * Z.D.P n)) (tilePick Z.D e M Z.pick n) y ≤ Z.tileCost M n y := by
  let B := (Z.D.enlarge e M).frame e 0
  let P := Z.D.P n
  let E := centredBox e (M * P)
  have hw := (L.samples P).traceWeight_eq B n
  have hc := (eventually_all_finset E).mpr (fun i _ => (L.samples P).clipped_shift
    Metric.isBounded_closedBall ((convex_closedBall _ _).addHaar_frontier volume) hR i)
  change ∀ᵐ y ∂sampleLaw L Z.D n, _
  filter_upwards [Z.tiled_control hR hm n,unitMass_ae hw,unitMass_ae hc] with y hy h₁ h₂
  refine le_trans (le_of_eq ?_) hy
  unfold wordLoss enlargedCost
  refine congrArg (fun a : ℝ => a / (cube e P).card) (Finset.sum_congr rfl ?_)
  intro i hi
  unfold blockTerm
  rw [h₂ i hi]
  have ht : traceWeight e (A.T (Z.D.P n)) (timedShift e i y) =
      wordMark (principalRow (B.T n)) (rowResidue B n y) i := h₁ i
  rw [ht]
  rfl

end SarnakK.OrdinaryLaw
