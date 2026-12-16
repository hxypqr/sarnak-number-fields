module

public import SarnakK.HeckeBridgeMatchedInput
public import SarnakK.HeckeBridgeMoving

/-!
# Maximal decay for tests with any fixed initial cut count

The early blocks need only be representable by a fixed number of
linear cuts of the model waves. The count may vary with the initial
complexity index. This applies equally to translated integer tests
and to tests already clipped in lattice coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {e : Coordinates K} {S U : Set (𝓞 K → ℂ)} {L : ℝ} {j : ℕ}

theorem piece_mesh_start (hL : 1 < L)
    (hs : ∀ H h, pieceWords e U H h ⊆ cutWords e S j h) :
    ∀ᶠ Y : ℝ in atTop, ∀ {h H : ℕ}, 0 < h → h ≤ H →
    ∀ F : Test, (∀ x ∉ annulus K (2*L) (h*Y), F x = 0) → LocalPieces e U H F →
      F ∈ cutMesh e S j (meshWidth L 0) Y h := by
  obtain ⟨C,_,hg⟩ := annulus_grid e (show 1 < 2*L by linarith)
  filter_upwards [hg 1 zero_lt_one] with Y hy
  intro h H hh hle F hout hf
  have G := hy h hh
  unfold cutMesh
  rw [meshWidth_zero,← G.words_eq]
  refine ⟨G.toGrid.read F,?_,G.toGrid.write_read (G.covers hout)⟩
  intro y
  exact (local_piece hf hle ((h:𝓞 K)*y.val)).imp_right
    (Or.imp (fun h' => hs _ _ h') (fun h' => hs _ _ h'))

theorem piece_mesh_steps (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K) (hL : 1 < L) (j : ℕ) :
    ∃ s : ℕ → ℕ → JumpSource A, ∀ p : ℕ → JumpLimits, ∃ k N : ℕ → ℕ, k 0 = j ∧
    ∀ {D m t H X h ℓ Y}, JumpSchedule K p N D m t H X h ℓ Y →
    ∀ i < m, (p i).LayerAllowed (s i (p i).steps) (4*L) t
      ((h i:ℝ)*Y) ((h (i+1):ℝ)*Y)
      (cutMesh e S (k i) (meshWidth L i) Y (h i))
      (cutMesh e S (k (i+1)) (meshWidth L (i+1)) Y (h (i+1))) := by
  choose s hs using fun i => model.allowed apx A hm (meshWidth_bounds hL i).1
    (meshWidth_bounds hL i).2.1 ((meshWidth_bounds hL (i+1)).2.2.trans
      (show 3*L < 4*L by linarith))
  refine ⟨s,fun p => ?_⟩
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) j fun i c => returnCuts K c (p i).steps
  choose N hN using fun i => hs i (p i) (k i)
  refine ⟨k,N,rfl,?_⟩
  intro D m t H X h ℓ Y schedule i hi
  obtain ⟨hn,h₁,h₂,h₃,h₄,h₅⟩ := schedule.early i hi
  rw [schedule.next]
  exact hN i (schedule.dyadic i) hn h₁ h₂ h₃ h₄ h₅

theorem piece_mesh_threshold {D : ℕ} {P : ℕ → ℕ → ℝ → Prop}
    (h : ∀ᶠ t : ℕ in atTop, ∀ H : ℕ, (∃ a : ℕ, H = 2^a) → t^8 ≤ H →
      H ≤ (t+1)^19 → H ≤ 2^t → D^7 ≤ t → ∀ᶠ Y : ℝ in atTop, P t H Y) :
    ∃ T : ℕ, ∃ V : ℕ → ℕ → ℝ,
    ∀ {p N m t H X h ℓ Y}, JumpSchedule K p N D m t H X h ℓ Y →
      T ≤ t → V t (h m) ≤ Y → P t (h m) Y := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let good (t H : ℕ) := T ≤ t ∧ (∃ a : ℕ, H = 2^a) ∧ t^8 ≤ H ∧
    H ≤ (t+1)^19 ∧ H ≤ 2^t ∧ D^7 ≤ t
  have hh (t H : ℕ) : ∀ᶠ Y in atTop, good t H → P t H Y := by
    by_cases hg : good t H
    · obtain ⟨ht,hp,h₁,h₂,h₃,h₄⟩ := hg
      filter_upwards [hT t ht H hp h₁ h₂ h₃ h₄] with Y hy
      exact fun _ => hy
    exact Eventually.of_forall fun _ h => (hg h).elim
  choose V hV using fun t H => eventually_atTop.1 (hh t H)
  refine ⟨T,V,?_⟩
  intro p N m t H X h ℓ Y s ht hv
  exact hV t (h m) Y hv ⟨ht,s.dyadic m,s.late⟩

def BallSupply.PieceData (A : BallSupply K) (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ r : ℕ, ∃ (S : Set Test) (j : ℕ),
    (∀ H h : ℕ, pieceWords e (tests r) H h ⊆ cutWords e S j h) ∧
    CutModel e S ∧ ShortCutApproximation e S ∧ A.MeshTerminal e S

variable {A : BallSupply K} {tests : ℕ → Set (𝓞 K → ℂ)}

set_option maxHeartbeats 2400000 in
theorem BallSupply.PieceData.moving (h : A.PieceData e tests) (hm : MitsuiBalls K) :
    A.MovingLayerModels e tests := by
  intro r L hL H X hH hX _ δ _
  obtain ⟨S,j,hs,model,apx,terminal⟩ := h r
  obtain ⟨s,hiter⟩ := piece_mesh_steps model apx A hm hL j
  refine ⟨4*L,by linarith,fun i _ => s i,?_⟩
  intro v p _ hv _ M R hM hR D hD
  obtain ⟨k,N,hk,hN⟩ := hiter p
  obtain ⟨B,J,hB,hJ,hj⟩ := terminal L hL D hD
  refine ⟨D,le_rfl,fun _ => J,fun _ => hJ,?_⟩
  intro d
  choose ξ hξ hc using fun m => hj M R _ hM hR (half_pos (hv m)) (d m) (k m)
  refine ⟨ξ,hξ,?_⟩
  intro c hc'
  choose C G hC hG htop using fun m => hc m (c m) (hc' m)
  refine ⟨C,G,hC,hG,?_⟩
  choose T V hv' using fun m => piece_mesh_threshold (K := K) (htop m)
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.1
    ((piece_mesh_start hL hs).and (mesh_uniform_support e model.unit hL))
  obtain ⟨m,t,_,ht,hslow,hfit⟩ :=
    jump_selection K p N D B T (fun i n h => max Y₀ (V i n h)) hH hX
  refine ⟨t,fun i => B*t i,m,ht,hslow,?_⟩
  filter_upwards [hfit] with i hi
  obtain ⟨ht',h,ℓ,Y,schedule,hy,hy'⟩ := hi
  obtain ⟨hy₀,hy₁⟩ := max_le_iff.mp hy'
  have hpos (j) : 0 < h j := by obtain ⟨a,ha⟩ := schedule.dyadic j; rw [ha]; positivity
  obtain ⟨hstart,hend⟩ := h₀ Y hy₀
  have hsub : cutMesh e S (k (m i)) (meshWidth L (m i)) Y (h (m i)) ⊆
      cutMesh e S (k (m i)) (3*L) Y (h (m i)) :=
    cutMesh_mono (zero_lt_one.trans (meshWidth_bounds hL _).1) (meshWidth_bounds hL _).2.2.le
      schedule.positive.le le_rfl
  refine ⟨Nat.mul_le_mul_right _ hB,?_⟩
  intro F _ hout hf
  refine ⟨fun n => (h n:ℝ)*Y,fun n => cutMesh e S (k n) (meshWidth L n) Y (h n),
    schedule.center,?_,hN schedule,fun f hf => hend _ _ (hpos _) f (hsub hf),?_⟩
  · dsimp only
    rw [hk]
    exact hstart (hpos 0) schedule.base F (by rwa [schedule.center]) hf
  exact fun f hf => hv' (m i) schedule ht' hy₁ hy f (hsub hf)

theorem BallSupply.PieceData.maximal (h : A.PieceData e tests) (hm : MitsuiBalls K) :
    MaximalTestDecay e tests :=
  maximalTestDecay_of_sparse (sparse_of_separated (A.sparse_of_moving_layers e (h.moving hm)))

end SarnakK.Hecke
