module

public import SarnakK.HeckeBridgeMeshIteration
public import SarnakK.HeckeBridgeMoving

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

set_option maxHeartbeats 2000000 in
theorem BallSupply.MeshData.moving (h : A.MeshData e W) (hm : MitsuiBalls K) :
    A.MovingLayerModels e (pulledTests e W) := by
  intro r L hL H X hH hX _ δ _
  obtain ⟨S,hs,model,apx,terminal⟩ := h r
  obtain ⟨s,hiter⟩ := mesh_iteration model apx A hm hL
  refine ⟨4*L,by linarith,fun j _ => s j,?_⟩
  intro v p _ hv _ M R hM hR D hD
  obtain ⟨N,hN⟩ := hiter p
  obtain ⟨B,J,hB,hJ,hj⟩ := terminal L hL D hD
  refine ⟨D,le_rfl,fun _ => J,fun _ => hJ,?_⟩
  intro d
  choose ξ hξ hc using fun m => hj M R _ hM hR (half_pos (hv m)) (d m) (meshCuts K p m)
  refine ⟨ξ,hξ,?_⟩
  intro c hc'
  choose C G hC hG htop using fun m => hc m (c m) (hc' m)
  refine ⟨C,G,hC,hG,?_⟩
  choose T U hu using fun m => mesh_end model hL p m (htop m)
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.1 (mesh_start (e := e) hL hs)
  obtain ⟨m,t,_,ht,hslow,hfit⟩ :=
    jump_selection K p N D B T (fun i j h => max Y₀ (U i j h)) hH hX
  refine ⟨t,fun j => B*t j,m,ht,hslow,?_⟩
  filter_upwards [hfit] with j hj
  obtain ⟨ht',h,ℓ,Y,schedule,hy,hy'⟩ := hj
  obtain ⟨hy₀,hy₁⟩ := max_le_iff.mp hy'
  refine ⟨Nat.mul_le_mul_right _ hB,?_⟩
  intro F _ hout hf
  obtain ⟨hunit,hterminal⟩ := hu (m j) schedule ht' hy₁ hy
  exact ⟨fun k => (h k:ℝ)*Y,meshStage e S p L Y h,schedule.center,
    h₀ Y hy₀ schedule F hout hf,hN schedule,hunit,hterminal⟩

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
