module

public import SarnakK.RaisingBridgeInterior

/-!
# A terminal witness from an estimate on single top atoms

All inputs at levels below the top are now supplied by the local
directional approximation and the polynomial wave net. The last
estimate is on an ordinary clipped dictionary and can be stated
without any knowledge of the chosen profile.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Amplification

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

set_option maxHeartbeats 2000000 in
theorem CutModel.tower_witness (model : CutModel e S) (apx : CellCutApproximation A e S)
    {L : ℝ} (hL : 1 < L) {J : ℕ} (hJ : 2 ≤ J)
    {B R η : ℝ} (hB : 0 < B) (hR : 0 < R) (d : Parameters J B R η) (k : ℕ) :
    ∃ ξ C G : ℝ, 0 < ξ ∧ 0 ≤ C ∧ 0 ≤ G ∧ ∀ c : ℝ, 0 < c →
      ∀ᶠ i : ℕ in atTop, ∀ {h : ℕ} {Y : ℝ} {P : Finset (𝓞 K)},
      ShortScale K i h Y → A.Cell i ξ c P →
      ∀ (I : Finset ℕ) (Q : ℕ → Finset (𝓞 K)),
      (∀ X ∈ cutMesh e S (towerCuts K k (2*(d.N+J))) (2^J*(8*L)) Y (towerSide i h (J-1)),
        ∀ u ∈ I, |totalPair P (Q u) J X| ≤ atomCutoff d C) →
      2*G^2 ≤ liftCutoff d G * (P.card : ℝ) ∧
      ∀ F ∈ cutMesh e S k (3*L) Y h,
        WaveWitness d P (towerBase K i h L Y) I Q F C G (atomCutoff d C) (liftCutoff d G) := by
  let H := 2*(d.N+J)
  obtain ⟨a,b,ha,hb,hgeom⟩ := tower_geometry e J H hL
  obtain ⟨ξ,hξ,hshape⟩ := profile_of_cell A ha
  obtain ⟨C₁,hC₁,hpull⟩ := model.tower_pull hL hb (by omega : 0 < J)
  obtain ⟨C₂,hC₂,hinterior⟩ := model.interior apx hL hb hR d
  let C := max C₁ C₂
  have hC : 0 ≤ C := zero_le_one.trans (hC₁.trans (le_max_left _ _))
  obtain ⟨G,hG,hraise⟩ := hinterior C (le_max_right _ _)
  obtain ⟨_,_,he,_⟩ := explicit_cutoffs d hB hR C hG
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (hgeom.and hpull)
  refine ⟨ξ,C,G,hξ,hC,hG,?_⟩
  intro c hc
  filter_upwards [hraise k he hc,A.cell_card_threshold hc he G 0,
    (gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀)] with i hstep hcard hy
  intro h Y P hs hcell I Q htop
  obtain ⟨hg,hpull'⟩ := hY₀ _ (hy.trans hs.large)
  obtain ⟨r,hr,hp⟩ := hshape hcell
  have hsub : P ⊆ annulus K 2 (2^i : ℕ) := by
    intro p hmem
    exact mem_annulus.mpr (scaled_arch_bounds (by positivity) (A.scaled _ p (hcell.1 hmem)))
  obtain ⟨W,hW⟩ := hpull' (k := k) (show C₁ ≤ C from le_max_left _ _)
    hg hr hs.side_positive hsub hp
  refine ⟨by simpa using hcard ξ P hcell,?_⟩
  intro F hF
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [hW,hg.initial]
    exact hF
  · rw [hW]
    exact fun _ hX => hX.1
  · rw [hW]
    exact fun X hX => htop X (hg.terminal hr (by omega) hX)
  rw [hW]
  intro n hn j hj hj' X hX _ _
  cases j with
  | zero => omega
  | succ j => exact hstep n hn j (by omega) hs hg hr hcell hp X hX

end SarnakK.PrimeTransfer
