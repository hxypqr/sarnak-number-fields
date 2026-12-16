module

public import SarnakK.RowBridgeMass
public import SarnakK.RowBridgeShapeTiles

/-!
# Existence of the exact sampled window at every nonzero integral multiplier
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

set_option maxHeartbeats 1800000 in
theorem make_window (e : Coordinates K) (hR : Tendsto R (U : Filter ℕ) atTop)
    {a : 𝓞 K} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) (L : ℕ) :
    ∃ A : EntropyWindow e R U, WindowShape e A a r L := by
  let p := Ideal.span ({a} : Set (𝓞 K))
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  let _ := quotientAlphabet hp
  obtain ⟨s⟩ := short_section e ha (show Ideal.span {a} = p from rfl)
  let Ω := timeMul e a '' closedBall (0 : E) r
  have hΩ : Bornology.IsBounded Ω :=
    ((isCompact_closedBall _ _).image (timeMul e a).continuous).isBounded
  have hb : volume (frontier Ω) = 0 := by
    have hc : Convex ℝ Ω := (convex_closedBall _ _).linear_image (timeMul e a).toLinearMap
    exact hc.addHaar_frontier volume
  obtain ⟨μ,hμ,_⟩ := timed_limit e Ω hΩ R U hR
  have hm := shaped_mass hR ha hr (show Ω = _ from rfl) hΩ hb hμ
  have hpos : 0 < (μ : Measure (TimedOrbit K)).real Set.univ := by
    rw [hm]
    have h : 0 < (Ideal.absNorm p : ℝ) := by rw [← ideal_quotient_card]; positivity
    exact mul_pos h (by positivity)
  have hsite : (centredBox e (L : ℝ)).Nonempty := by
    rw [← Finset.card_pos,centredBox_card]
    positivity
  let _ := hsite.to_subtype
  let A : EntropyWindow e R U := {
    V := (𝓞 K ⧸ p) × ↥(centredBox e (L : ℝ))
    finiteSites := inferInstance
    hasSite := inferInstance
    site := s.tile L
    injective := s.tile_injective L
    region := Ω
    bounded := hΩ
    boundary := hb
    law := μ
    finiteLaw := inferInstance
    positive := hpos
    sampled := hμ }
  refine ⟨A,ha,hr,rfl,s.tile_outer L,s.tile_inner L,?_⟩
  change Fintype.card ((𝓞 K ⧸ p) × ↥(centredBox e (L : ℝ))) = Ideal.absNorm p * _
  rw [Fintype.card_prod,ideal_quotient_card,Fintype.card_coe,centredBox_card,Nat.floor_natCast]

end SarnakK.OrdinaryLaw
