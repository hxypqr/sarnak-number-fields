module

public import SarnakK.TowerReindex
public import SarnakK.HeckeBridgeUniversal
public import SarnakK.HeckeBridgeMatchedEndpoint

/-!
# A short-box maximal estimate for clipped tests at matched scales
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

theorem cut_matched_maximal (model : CutModel e S) (hp : PhaseStable S)
    (hm : A.MatchedTerminal e S)
    (hq : ∀ r : ℕ, ∀ L δ : ℝ, 1 < L → 0 < δ →
      ∃ q : MeshSequence A e (clipped S r) L δ, q.Bounded) :
    MaximalTestDecay e (clipped S) := by
  apply maximalTestDecay_of_sparse
  apply sparse_of_separated
  apply BallSupply.CoveredData.sparse (A := A)
  intro r
  refine ⟨clipped S r,?_,clipped_unit model.unit,terminal_reindex hm r,hq r⟩
  intro L hL
  filter_upwards [piece_mesh_start hL (piece_clipped e model.affine hp r)] with Y hy
  intro p N D m t H X h ℓ s F hout hf
  obtain ⟨a,ha⟩ := s.dyadic 0
  exact hy (by rw [ha]; positivity) s.base F (by rwa [s.center]) hf

end SarnakK.Hecke
