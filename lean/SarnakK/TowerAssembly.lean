module

public import SarnakK.TowerTerminal
public import SarnakK.TowerMaximal
public import SarnakK.HeckeBridgeBounded
public import SarnakK.RowSignMitsui
public import SarnakK.SignBridgeEndpoint

/-!
# The two arithmetic inputs for maximal decay on clipped boxes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


open WeightedDescent.Harmonic

theorem cut_maximal_of_tower (hm : MitsuiEstimate K)
    (model : CutModel e S) (hp : PhaseStable S) (ha : ThinBall A)
    (apx : TowerCellCutApproximation A e S) (hs : TowerSmoothMarkedDecay A e S) :
    MaximalTestDecay e (clipped S) := by
  have terminal := model.matched_terminal_of_smooth ha apx hs
  exact cut_matched_maximal model hp terminal fun r L δ hL hδ =>
    mesh_bounded hm.balls hm.quantitative (model.clipped_model r) (apx.reindex r) hL hδ

theorem both_of_tower_estimates {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiEstimate K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (h : Hypothesis K → ∀ e : Coordinates K, ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ),
      sourceWaves K (unitWaves W r) ⊆ S ∧ CutModel e S ∧ PhaseStable S ∧
        BandApproximation e S ∧ ∃ A : BallSupply K, ThinBall A ∧
          TowerCellCutApproximation A e S ∧ TowerSmoothMarkedDecay A e S) :
    Theorem12 K ∧ Theorem11 K := by
  apply both_of_band_approximation hi hm.balls hv
  intro hK e r
  obtain ⟨S,hS,model,hp,hband,A,ha,hapx,hs⟩ := h hK e r
  exact ⟨S,hS,model,hband,cut_maximal_of_tower hm model hp ha hapx hs⟩

end SarnakK.Hecke
