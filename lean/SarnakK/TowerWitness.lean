module

public import SarnakK.TowerLift
public import SarnakK.TowerCells
public import SarnakK.TowerGeometryRate

/-!
# A terminal witness uniform across all varying heights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


open Amplification

set_option maxHeartbeats 2200000 in
theorem CutModel.tower_witness_rate (model : CutModel e S)
    (apx : TowerCellCutApproximation A e S) {L : ℝ} (hL : 1 < L) {J : ℕ} (hJ : 2 ≤ J)
    {B R : ℝ} {η : ℕ → ℝ} (hB : 0 < B) (hR : 0 < R)
    {d : ∀ m, Parameters J B R (η m)} (hd : ControlledParameters d)
    {k : ℕ → ℕ} (hk : TowerBound k) :
    ∃ ξ G : ℕ → ℝ, ∃ C : ℝ, (∀ m, 0 < ξ m) ∧ RealTowerBound (fun m => (ξ m)⁻¹) ∧
    0 ≤ C ∧ (∀ m, 0 ≤ G m) ∧ ∀ c : ℕ → ℝ, (∀ m, 0 < c m) →
    RealTowerBound (fun m => (c m)⁻¹) →
    TowerEventually (fun m i => ∀ {h : ℕ} {Y : ℝ} {P : Finset (𝓞 K)},
      ShortScale K i h Y → A.Cell i (ξ m) (c m) P →
      ∀ (I : Finset ℕ) (Q : ℕ → Finset (𝓞 K)),
      (∀ X ∈ cutMesh e S (towerCuts K (k m) (2*((d m).N+J))) (2^J*(8*L)) Y
          (towerSide i h (J-1)), ∀ u ∈ I, |totalPair P (Q u) J X| ≤ atomCutoff (d m) C) →
      2*(G m)^2 ≤ liftCutoff (d m) (G m) * (P.card : ℝ) ∧
      ∀ F ∈ cutMesh e S (k m) (3*L) Y h,
        WaveWitness (d m) P (towerBase K i h L Y) I Q F C (G m)
          (atomCutoff (d m) C) (liftCutoff (d m) (G m))) := by
  let H (m) := 2*((d m).N+J)
  obtain ⟨b,hb,Y₀,hY₀,hgeom⟩ := tower_geometry_rate e J hL hd.height
  obtain ⟨C₁,hC₁,hpull⟩ := model.tower_pull hL hb (by omega : 0 < J)
  obtain ⟨C₂,hC₂,hinterior⟩ := model.interior_rate apx hL hb hR hd
  let C := max C₁ C₂
  have hC : 0 ≤ C := zero_le_one.trans (hC₁.trans (le_max_left _ _))
  obtain ⟨G,hG,hG',hraise⟩ := hinterior C (le_max_right _ _)
  let ξ (m) := (stepMargin (H m)-1)/2
  have hξ (m) : 0 < ξ m := half_pos (sub_pos.mpr (stepMargin_gt _))
  have he (m) := (explicit_cutoffs (d m) hB hR C (hG m)).2.2.1
  have he' := hd.lift hG' hG
  obtain ⟨Y₁,hY₁⟩ := eventually_atTop.mp hpull
  refine ⟨ξ,G,C,hξ,stepMargin_radius hd.height,hC,hG,?_⟩
  intro c hc hc'
  have hg := TowerEventually.grid K (hY₀.maximum (.const Y₁))
  apply ((hg.and (hraise hk he hc he' hc')).and
    (A.cell_diagonal_rate hc hc' he he' hG hG')).mono
  rintro m i ⟨⟨hy,hstep⟩,hcard⟩ h Y P hs hcell I Q htop
  obtain ⟨hy₀,hy₁⟩ := max_le_iff.mp (hy.trans hs.large)
  have hgeo := hgeom m Y hy₀
  obtain ⟨r,hr,hp⟩ := profile_at_margin A (stepMargin_gt (H m)) hcell
  have hsub : P ⊆ annulus K 2 (2^i : ℕ) := by
    intro p hmem
    exact mem_annulus.mpr (scaled_arch_bounds (by positivity) (A.scaled _ p (hcell.1 hmem)))
  obtain ⟨W,hW⟩ := hY₁ Y hy₁ (k := k m) (show C₁ ≤ C from le_max_left _ _)
    hgeo hr hs.side_positive hsub hp
  refine ⟨hcard _ _ hcell,?_⟩
  intro F hF
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [hW,hgeo.initial]
    exact hF
  · rw [hW]
    exact fun _ hX => hX.1
  · rw [hW]
    exact fun X hX => htop X (hgeo.terminal hr (by omega) hX)
  rw [hW]
  intro n hn j hj hj' X hX _ _
  cases j with
  | zero => omega
  | succ j => exact hstep n hn j (by omega) hs hgeo hr hcell hp X hX

end SarnakK.PrimeTransfer
