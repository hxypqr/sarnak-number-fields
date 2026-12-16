module

public import SarnakK.HeckeBridgeMeshChain
public import SarnakK.HeckeBridgeDiagonal
public import SarnakK.RaisingBridgeAllowed

/-!
# Iterating clipped meshes with changing numbers of cuts

The source ball at the j-th jump is chosen before the current number
of cuts and the numerical threshold. The count added by a jump is
exact, independent of the block size and the primes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def meshCuts (K : Type) [Field K] [NumberField K] (p : ℕ → JumpLimits) : ℕ → ℕ
  | 0 => 2 * Module.finrank ℚ K
  | j+1 => returnCuts K (meshCuts K p j) (p j).steps

theorem meshCuts_eq (K : Type) [Field K] [NumberField K] (p : ℕ → JumpLimits) (m : ℕ) :
    meshCuts K p m = 2*Module.finrank ℚ K +
      (∑ j ∈ Finset.range m, (p j).steps) * (4*Module.finrank ℚ K) := by
  induction m with
  | zero => simp [meshCuts]
  | succ m ih =>
    rw [meshCuts,returnCuts,ih,Finset.sum_range_succ,add_mul,add_assoc]

def meshStage (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (p : ℕ → JumpLimits)
    (L Y : ℝ) (h : ℕ → ℕ) (j : ℕ) :=
  cutMesh e S (meshCuts K p j) (meshWidth L j) Y (h j)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L : ℝ}

set_option maxHeartbeats 1100000 in
theorem mesh_iteration (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K) (hL : 1 < L) :
    ∃ s : ℕ → ℕ → JumpSource A, ∀ p : ℕ → JumpLimits, ∃ N : ℕ → ℕ,
    ∀ {D m t H X h ℓ Y}, JumpSchedule K p N D m t H X h ℓ Y →
    ∀ j < m, (p j).LayerAllowed (s j (p j).steps) (4*L) t
      ((h j:ℝ)*Y) ((h (j+1):ℝ)*Y)
      (meshStage e S p L Y h j) (meshStage e S p L Y h (j+1)) := by
  choose s hs using fun j => model.allowed apx A hm (meshWidth_bounds hL j).1
    (meshWidth_bounds hL j).2.1 ((meshWidth_bounds hL (j+1)).2.2.trans
      (show 3*L < 4*L by linarith))
  refine ⟨s,fun p => ?_⟩
  choose N hN using fun j => hs j (p j) (meshCuts K p j)
  refine ⟨N,?_⟩
  intro D m t H X h ℓ Y schedule j hj
  obtain ⟨hn,h₁,h₂,h₃,h₄,h₅⟩ := schedule.early j hj
  unfold meshStage
  rw [schedule.next,meshCuts]
  exact hN j (schedule.dyadic j) hn h₁ h₂ h₃ h₄ h₅

theorem mesh_start (hL : 1 < L)
    {W : ℕ → Set (ℤ → ℂ)} {r : ℕ} (hs : sourceWaves K (W r) ⊆ S) :
    ∀ᶠ Y : ℝ in atTop, ∀ {p N D m t H X h ℓ}, JumpSchedule K p N D m t H X h ℓ Y →
      ∀ F : 𝓞 K → ℂ, (∀ x ∉ annulus K (2*L) X, F x = 0) →
      LocalPieces e (pulledTests e W r) H F → F ∈ meshStage e S p L Y h 0 := by
  filter_upwards [mesh_initial (e := e) hL hs] with Y hy
  intro p N D m t H X h ℓ s F hout hf
  obtain ⟨a,ha⟩ := s.dyadic 0
  exact hy (by rw [ha]; positivity) s.base F (by rwa [s.center]) hf

variable {A : BallSupply K}

def MeshEnd (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (p : ℕ → JumpLimits) (m : ℕ) {J : ℕ} {M R η : ℝ} (d : Parameters J (2*(M+1)) R η)
    (ξ c C G L : ℝ) (D B t : ℕ) (h : ℕ → ℕ) (Y : ℝ) : Prop :=
  (∀ F ∈ meshStage e S p L Y h m, (∀ x, ‖F x‖ ≤ 1) ∧
    (∀ x ∉ annulus K (2*(4*L)) ((h m:ℝ)*Y), F x = 0)) ∧
  A.TerminalWaves d ξ c C G (4*L) ((h m:ℝ)*Y) D t (B*t) (meshStage e S p L Y h m)

set_option maxHeartbeats 1000000 in
theorem mesh_end (model : CutModel e S) (hL : 1 < L) (p : ℕ → JumpLimits) (m : ℕ)
    {J : ℕ} {M R η : ℝ} {d : Parameters J (2*(M+1)) R η}
    {ξ c C G : ℝ} {D B : ℕ}
    (htop : ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, (∃ a : ℕ, h=2^a) → t^8 ≤ h →
      h ≤ (t+1)^19 → h ≤ 2^t → D^7 ≤ t → ∀ᶠ Y : ℝ in atTop, gridRadius K (D*t) ≤ Y →
      A.TerminalWaves d ξ c C G (4*L) (h*Y) D t (B*t) (cutMesh e S (meshCuts K p m) (3*L) Y h)) :
    ∃ T : ℕ, ∃ U : ℕ → ℕ → ℝ, ∀ {N t H X h ℓ Y}, JumpSchedule K p N D m t H X h ℓ Y →
      T ≤ t → U t (h m) ≤ Y → gridRadius K (D*t) ≤ Y →
      MeshEnd A e S p m d ξ c C G L D B t h Y := by
  obtain ⟨N₀,hN⟩ := mesh_final model hL (meshCuts K p m)
  obtain ⟨T,hT⟩ := eventually_atTop.1 htop
  let goal (t H : ℕ) (Y : ℝ) := gridRadius K (D*t) ≤ Y →
    A.TerminalWaves d ξ c C G (4*L) (H*Y) D t (B*t) (cutMesh e S (meshCuts K p m) (3*L) Y H)
  let good (t H : ℕ) := T ≤ t ∧ (∃ a : ℕ, H = 2^a) ∧ t^8 ≤ H ∧
    H ≤ (t+1)^19 ∧ H ≤ 2^t ∧ D^7 ≤ t
  have hh (t H : ℕ) : ∀ᶠ Y in atTop, good t H → goal t H Y := by
    by_cases hg : good t H
    · obtain ⟨ht,hp,h₁,h₂,h₃,h₄⟩ := hg
      filter_upwards [hT t ht H hp h₁ h₂ h₃ h₄] with Y hy
      exact fun _ => hy
    exact Eventually.of_forall fun _ h => (hg h).elim
  choose U hU using fun t H => eventually_atTop.1 (hN.and (hh t H))
  refine ⟨N₀+T,U,?_⟩
  intro N t H X h ℓ Y s ht hu hy
  obtain ⟨hunit,hterm⟩ := hU t (h m) Y hu
  have hN₀ : N₀ ≤ h m := (show N₀ ≤ t by omega).trans
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans s.late.1)
  have hsub : meshStage e S p L Y h m ⊆ cutMesh e S (meshCuts K p m) (3*L) Y (h m) :=
    cutMesh_mono (zero_lt_one.trans (meshWidth_bounds hL m).1) (meshWidth_bounds hL m).2.2.le
      s.positive.le le_rfl
  exact ⟨fun F hF => hunit _ hN₀ F (hsub hF),fun F hF =>
    hterm ⟨by omega,s.dyadic m,s.late⟩ hy F (hsub hF)⟩

end SarnakK.Hecke
