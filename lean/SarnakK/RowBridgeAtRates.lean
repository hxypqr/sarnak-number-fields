module

public import SarnakK.RowBridgeVolume
public import SarnakK.RowBridgeFinalWord

/-!
# Closing the row budgets on two actual slices of the scheduled histories
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {A : RowAnalysis e} {P : BallSupply K}
    {N n q : ℕ} {M X H : ℝ} (s : RowBounds A P N M)
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {B D : EntropyState e R U} {ξ ζ : ℝ} (lo : EntropySlice B ξ) (up : EntropySlice D ζ)
local notation "dK" => Module.finrank ℚ K

include s in
set_option maxHeartbeats 2500000 in
theorem RowBounds.regime
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hx : 1 ≤ X) (hq : X ≤ (q : ℝ)^dK) (hQ : (q : ℝ)^dK ≤ 2^dK * X)
    (hs : (N : ℝ)^dK * X ≤ (n : ℝ)^dK)
    (hs' : (n : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * X))
    (hlo : Fintype.card lo.state.V = lowerSiteCount e q)
    (hup : (Fintype.card up.state.V : ℝ) = (n : ℝ)^dK)
    (hH : (lowerSiteCount e q : ℝ) ≤ H) (hsep : H^3 ≤ (N : ℝ)^dK / 2)
    {a b g f : ℝ} (hl : B.Rate a g) (hu : D.Rate b f) (hζ : 0 ≤ ζ)
    (hlow : ξ * M^6 ≤ Real.exp g) (hhigh : ζ * M^3 * H^6 ≤ Real.exp f) :
    RowRegime M H (Fintype.card lo.state.V) (Fintype.card up.state.V)
      ((N : ℝ)^dK / 2) (2 * (N : ℝ)^dK) (Fintype.card ↥(P.T N))
      lo.state.cap lo.state.budget up.state.budget ∧
      max 1 up.state.budget ≤ finalWordBound M H ((N : ℝ)^dK) := by
  have hH' := (hx.trans (lowerSiteCount.bounds e hx hq hQ).1).trans hH
  have hm : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 8).trans s.slow
  obtain ⟨_,h₁,h₂⟩ := s.volumes hx hq hQ hs hs'
  have hv : (Fintype.card up.state.V : ℝ) ≤ M * (N : ℝ)^dK * H := by
    rw [hup]
    refine h₂.trans (mul_le_mul ?_ hH (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_left (half_le_self (by positivity)) (by positivity)
  have h₃ := up.record_rate hR hu (by positivity) (by positivity) (by positivity) hζ hv hhigh
  have h₄ := finalWordBound_charge hm hH' (by positivity)
    ((le_max_right _ _).trans h₃)
  refine ⟨⟨s.slow,lo.state.cap_nonneg,?_,lo.low_rate hR hl hlow,h₄,?_,hsep,?_,?_,
    s.dense,s.log_band⟩,h₃⟩
  · rwa [hlo]
  · linarith only [show 0 ≤ (N : ℝ)^dK by positivity]
  · rwa [hlo,hup]
  · rwa [hlo,hup]

include s in
theorem RowBounds.final_cost
    {J V c d u : ℝ} (r : RowRegime M H J V ((N : ℝ)^dK / 2) (2 * (N : ℝ)^dK)
      (Fintype.card ↥(P.T N)) c d u) :
    Real.log N / H ≤ M⁻¹ ∧
    (H^5 * finalWordBound M H ((N : ℝ)^dK)) * Real.log N / (N : ℝ)^dK ≤ M⁻¹ := by
  have h := s.positive
  exact finalWordBound_room r.M_pos r.H_pos (by positivity) s.log
    ((show M^2 ≤ 2 * M^2 by linarith [sq_nonneg M]).trans r.enough)

end SarnakK.OrdinaryLaw
