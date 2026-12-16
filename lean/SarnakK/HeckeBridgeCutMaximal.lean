module

public import SarnakK.HeckeBridgeUniversal
public import SarnakK.RaisingBridgeCutStart
public import SarnakK.RaisingBridgeTop

/-!
# Maximal estimates for any fixed number of initial half-spaces
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
  {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

theorem cut_maximal (hm : MitsuiBalls K) (model : CutModel e S) (hp : PhaseStable S)
    (apx : ShortCutApproximation e S) (terminal : A.MeshTerminal e S) :
    MaximalTestDecay e (fun k => {f | CutWord S k f}) := by
  refine BallSupply.PieceData.maximal (A := A) ?_ hm
  intro r
  obtain ⟨j,hj⟩ := phase_start e model.affine hp r
  exact ⟨S,j,hj,model,apx,terminal⟩

theorem cut_maximal_of_cells (hm : MitsuiBalls K) (model : CutModel e S) (hp : PhaseStable S)
    (apx : ∀ H : BallSupply K, CellCutApproximation H e S)
    (top : TopCells A e S (fun _ _ _ => True)) :
    MaximalTestDecay e (fun k => {f | CutWord S k f}) :=
  cut_maximal hm model hp (short_of_cells apx) (model.mesh_terminal (apx A) top).unrestricted

end SarnakK.Hecke
