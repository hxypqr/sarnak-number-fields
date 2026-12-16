module

public import SarnakK.HeckeBridgeUniversal

/-!
# Reduction to one-cube approximation and the final mesh estimate

Starting from a translated inverse-theorem wave, select the jump
sources, choose the scales and run the varying-length iteration.
Every intermediate dictionary is constructed from the same waves.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {A : BallSupply K} {e : Coordinates K} {W : ℕ → Set (ℤ → ℂ)}

def BallSupply.MeshData (A : BallSupply K) (e : Coordinates K) (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ), sourceWaves K (W r) ⊆ S ∧
    CutModel e S ∧ ShortCutApproximation e S ∧ A.MeshTerminal e S

theorem BallSupply.MeshData.pieces (h : A.MeshData e W) :
    A.PieceData e (pulledTests e W) := by
  intro r
  obtain ⟨S,hs,hmodel,hapx,hterminal⟩ := h r
  exact ⟨S,2*Module.finrank ℚ K,fun _ _ => pieceWords_source le_rfl hs,
    hmodel,hapx,hterminal⟩

theorem BallSupply.MeshData.moving (h : A.MeshData e W) (hm : MitsuiBalls K) :
    A.MovingLayerModels e (pulledTests e W) :=
  h.pieces.moving hm

theorem BallSupply.MeshData.sparse (h : A.MeshData e W) (hm : MitsuiBalls K) :
    SparseSeparatedTests e (pulledTests e W) :=
  A.sparse_of_moving_layers e (h.moving hm)

theorem both_of_mesh_and_rows
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K, B.MeshData e W)
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨B,hB⟩ := hu hK
    refine both_of_sparse_and_mixtures hi ?_ (mixtures_of_predicted_rows hs.origin (hp hK))
    exact fun _ e => sparse_of_separated ((hB e).sparse hs)
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
