module

public import SarnakK.HeckeBridgeRealBounds
public import SarnakK.HeckeBridgeMatched

/-!
# Local terminal estimates at the matched height

Here the terminal wave estimate is asked only at heights for which
the dyadic index is comparable to the double logarithm. The threshold
can vary with the angular width and the requested correlation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L : ℝ}

def BallSupply.MatchedTerminal (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
  ∀ M R : ℝ, 0 < M → 0 < R → ∀ η : ℕ → ℝ, (∀ m, 0 < η m) →
    RealTowerBound (fun m => (η m)⁻¹) → ∀ k : ℕ → ℕ, TowerBound k →
    ∃ d : ∀ m, Parameters J (2*(M+1)) R (η m), ∃ ξ : ℕ → ℝ,
    (∀ m, 0 < ξ m) ∧ RealTowerBound (fun m => (ξ m)⁻¹) ∧
    ∀ c : ℕ → ℝ, (∀ m, 0 < c m) → RealTowerBound (fun m => (c m)⁻¹) →
    ∃ C G : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ (∀ m, 0 ≤ G m) ∧
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m t : ℕ, T m ≤ t →
    ∀ h : ℕ, (∃ a : ℕ, h=2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t → D^7 ≤ t →
    ∀ Y : ℝ, MatchedScale K D t Y →
    A.TerminalWaves (d m) (ξ m) (c m) (C m) (G m) (4*L) (h*Y) D t (B*t)
      (cutMesh e S (k m) (3*L) Y h)

theorem mesh_uniform_support (e : Coordinates K)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ k h : ℕ, 0 < h →
      ∀ F ∈ cutMesh e S k (3*L) Y h,
        (∀ x, ‖F x‖ ≤ 1) ∧ (∀ x ∉ annulus K (2*(4*L)) (h*Y), F x = 0) := by
  have hl : 1 < 3*L := by linarith
  obtain ⟨C,_,hg⟩ := annulus_grid e hl
  filter_upwards [hg 1 zero_lt_one,grid_margins e hl (show (1:ℝ) < 4/3 by norm_num)]
    with Y hy hm
  intro k h hh F hF
  have G := hy h hh
  unfold cutMesh at hF
  rw [← G.words_eq] at hF
  refine ⟨G.toGrid.atom_unit (cutWords_unit hu) F hF,?_⟩
  obtain ⟨b,_,rfl⟩ := hF
  have hs := (hm h hh).1
  rw [show 4/3*(2*(3*L)) = 2*(4*L) by ring] at hs
  exact G.toGrid.write_supported hs b

theorem meshStage_sub {p : ℕ → JumpLimits} {Y : ℝ} {h : ℕ → ℕ} {m : ℕ}
    (hL : 1 < L) (hy : 0 < Y) :
    meshStage e S p L Y h m ⊆ cutMesh e S (meshCuts K p m) (3*L) Y (h m) :=
  cutMesh_mono (zero_lt_one.trans (meshWidth_bounds hL m).1) (meshWidth_bounds hL m).2.2.le
    hy.le le_rfl

end SarnakK.Hecke
