module

public import SarnakK.HeckeBridgeInitial
public import SarnakK.HeckeBridgeTerminal
public import SarnakK.RaisingBridgeCutPull

/-!
# The two ends of the mesh iteration

The first annulus has width 2L. The intermediate widths stay below
3L, and all dictionaries, including the last one, fit in the annulus
of width 8L. The last test is only needed on a single clipped mesh.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def BallSupply.MeshTerminal (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
  ∀ M R η : ℝ, 0 < M → 0 < R → 0 < η → ∀ d : Parameters J (2*(M+1)) R η,
  ∀ k : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ∀ c : ℝ, 0 < c → ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
  ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, (∃ a : ℕ, h=2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t →
    D^7 ≤ t → ∀ᶠ Y : ℝ in atTop, gridRadius K (D*t) ≤ Y →
    A.TerminalWaves d ξ c C G (4*L) (h*Y) D t (B*t) (cutMesh e S k (3*L) Y h)

def meshWidth (L : ℝ) (j : ℕ) := 3*L-L/((j:ℝ)+1)

theorem meshWidth_zero (L : ℝ) : meshWidth L 0 = 2*L := by simp [meshWidth]; ring

theorem meshWidth_bounds {L : ℝ} (hL : 1 < L) (j : ℕ) :
    1 < meshWidth L j ∧ meshWidth L j < meshWidth L (j+1) ∧ meshWidth L j < 3*L := by
  have hl := zero_lt_one.trans hL
  have hp : 0 < (j : ℝ)+1 := by positivity
  unfold meshWidth
  refine ⟨?_,sub_lt_sub_left ?_ _,sub_lt_self _ (by positivity)⟩
  · have h := div_le_self hl.le (by linarith : 1 ≤ (j : ℝ)+1)
    linarith
  exact div_lt_div_of_pos_left hl hp (by push_cast; linarith)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem mesh_initial {L : ℝ} (hL : 1 < L)
    {W : ℕ → Set (ℤ → ℂ)} {r : ℕ} (hs : sourceWaves K (W r) ⊆ S) :
    ∀ᶠ Y : ℝ in atTop, ∀ {h H : ℕ}, 0 < h → h ≤ H →
    ∀ F : 𝓞 K → ℂ, (∀ x ∉ annulus K (2*L) (h*Y), F x = 0) →
      LocalPieces e (pulledTests e W r) H F →
      F ∈ cutMesh e S (2*dK) (meshWidth L 0) Y h := by
  obtain ⟨C,_,hg⟩ := annulus_grid e (show 1 < 2*L by linarith)
  filter_upwards [hg 1 zero_lt_one] with Y hy
  intro h H hh hle F hout hf
  have G := hy h hh
  unfold cutMesh
  rw [meshWidth_zero,← G.words_eq]
  exact G.initial le_rfl hs hle hout hf

theorem mesh_final (model : CutModel e S) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ N : ℕ, ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ, N ≤ h →
      ∀ F ∈ cutMesh e S k (3*L) Y h,
      (∀ x, ‖F x‖ ≤ 1) ∧ (∀ x ∉ annulus K (2*(4*L)) (h*Y), F x = 0) := by
  obtain ⟨s,hs⟩ := cutMesh_book model (show 1 < 3*L by linarith)
    (show 2*(3*L) < 2*(4*L) by linarith) k
  obtain ⟨N,hN⟩ := hs zero_lt_one
  refine ⟨N,?_⟩
  filter_upwards [hN] with Y hy
  exact fun h hh F hF => ⟨(hy h hh).unit F hF,(hy h hh).out F hF⟩

end SarnakK.Hecke
