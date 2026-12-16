module

public import SarnakK.HeckeBridgeCounted
public import SarnakK.HeckeBridgeMeshEndpoint
public import SarnakK.RaisingBridgeTop

/-!
# Separating the last marked estimate from the intermediate lifts

The same cell approximation supplies short jumps and the interior of
the final finite tower. The qualitative version of the main implication
uses a terminal estimate valid at all sufficiently large radii for each
fixed dyadic index. The local statement retains any height restriction.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
  {W : ℕ → Set (ℤ → ℂ)} {good : ℕ → ℕ → ℝ → Prop}

theorem BallSupply.MeshTerminalAt.eventual (h : A.MeshTerminalAt e S good)
    (hgood : ∀ D : ℕ, 1 < D → ∀ᶠ t : ℕ in atTop, ∀ᶠ Y : ℝ in atTop, good D t Y) :
    A.MeshTerminal e S := by
  intro L hL D hD
  obtain ⟨B,J,hB,hJ,h₁⟩ := h L hL D hD
  refine ⟨B,J,hB,hJ,?_⟩
  intro M R η hM hR hη d k
  obtain ⟨ξ,hξ,h₂⟩ := h₁ M R η hM hR hη d k
  refine ⟨ξ,hξ,?_⟩
  intro c hc
  obtain ⟨C,G,hC,hG,h₃⟩ := h₂ c hc
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [h₃,hgood D hD] with t ht hg
  intro h hh hlow hhigh hle hD'
  filter_upwards [hg] with Y hy
  exact fun hY => ht h hh hlow hhigh hle hD' Y hY hy

def BallSupply.TopData (A : BallSupply K) (e : Coordinates K) (W : ℕ → Set (ℤ → ℂ))
    (good : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ), sourceWaves K (W r) ⊆ S ∧ CutModel e S ∧
    (∀ H : BallSupply K, CellCutApproximation H e S) ∧ TopCells A e S good

theorem BallSupply.TopData.local_estimates (h : A.TopData e W good) (hm : MitsuiBalls K)
    (r : ℕ) {L : ℝ} (hL : 1 < L) :
    ∃ S : Set (𝓞 K → ℂ), sourceWaves K (W r) ⊆ S ∧ CutModel e S ∧
    A.MeshTerminalAt e S good ∧ ∃ M T : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ q : MeshSequence A e S L δ, q.Counted M T := by
  obtain ⟨S,hs,model,apx,top⟩ := h r
  exact ⟨S,hs,model,model.mesh_terminal (apx A) top,
    mesh_counted model (short_of_cells apx) A hm hL⟩

theorem BallSupply.TopData.mesh (h : A.TopData e W good)
    (hgood : ∀ D : ℕ, 1 < D → ∀ᶠ t : ℕ in atTop, ∀ᶠ Y : ℝ in atTop, good D t Y) :
    A.MeshData e W := by
  intro r
  obtain ⟨S,hs,model,apx,top⟩ := h r
  exact ⟨S,hs,model,short_of_cells apx,(model.mesh_terminal (apx A) top).eventual hgood⟩

theorem both_of_top_cells_and_rows
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K,
      B.TopData e W (fun _ _ _ => True))
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_mesh_and_rows hi hs ?_ hp
  intro hK
  obtain ⟨A,h⟩ := hu hK
  exact ⟨A,fun e => (h e).mesh fun _ _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial⟩

end SarnakK.Hecke
