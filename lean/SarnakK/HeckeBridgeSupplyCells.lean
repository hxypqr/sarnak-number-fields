module

public import SarnakK.HeckeBridgeSupplyRate
public import SarnakK.TowerCells
public import SarnakK.MarkWaveTower

/-!
# Full subwindows as cells of a single fixed outer window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A : BallSupply K} {H : ℕ → BallSupply K}

theorem BallSupply.ControlledSupply.cells (h : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) :
    ∃ c : ℕ → ℝ, (∀ m, 0 < c m) ∧ RealTowerBound (fun m => (c m)⁻¹) ∧
      TowerEventually (fun m i => A.Cell i A.r (c m) ((H m).T (2^i))) := by
  obtain ⟨c,hc,hc',h⟩ := h.lower
  refine ⟨c,hc,hc',h.mono ?_⟩
  intro m i hi
  have hs := A.subball (H m) (hr m) (2^i)
  exact ⟨hs,hi.1,hi.2,1,Metric.mem_ball_self A.pos,
    fun p hp => Metric.mem_ball.mp ((A.full _ p).mp (hs hp)).2.2⟩

theorem BallSupply.ControlledSupply.full_rate (h : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) {ε G : ℕ → ℝ} (he : ∀ m, 0 < ε m)
    (he' : RealTowerBound (fun m => (ε m)⁻¹)) (hg : ∀ m, 0 ≤ G m)
    (hg' : RealTowerBound G) :
    TowerEventually (fun m i => ((H m).T (2^i)).Nonempty ∧
      (∀ p ∈ (H m).T (2^i), ∀ q ∈ (H m).T (2^i),
        OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p) ∧
      2 * G m^2 ≤ ε m * (((H m).T (2^i)).card : ℝ)) := by
  obtain ⟨c,hc,hc',hcell⟩ := h.cells hr
  apply (hcell.and (A.cell_diagonal_rate hc hc' he he' hg hg')).mono
  exact fun _ _ hi => ⟨hi.1.2.1,hi.1.comparable,hi.2 _ _ hi.1⟩

theorem BallSupply.ControlledSupply.short_rate (h : BallSupply.ControlledSupply H)
    (hr : ∀ m, (H m).r ≤ A.r) {e : Coordinates K} {S : Set Test}
    (apx : TowerCellCutApproximation A e S) {k : ℕ → ℕ}
    (hk : TowerBound k) (hk' : ∀ m, 2*dK ≤ k m)
    {t : ℕ → ℝ} (ht : ∀ m, 0 < t m) (ht' : RealTowerBound (fun m => (t m)⁻¹)) :
    TowerEventually (fun m i => ∀ h : ℕ, (∃ a : ℕ, h = 2^a) →
      (i+1)^7 ≤ h → h ≤ (i+1)^19 →
      CutApproximation e S (k m) (k m) ((H m).T (2^i)) (2^i*h) (t m)) := by
  obtain ⟨c,hc,hc',hcell⟩ := h.cells hr
  obtain ⟨T,hT,ha⟩ := apx k 0 hk hk' c t hc ht hc' ht'
  obtain ⟨N,hN,hn⟩ := hcell
  refine ⟨_,hN.maximum hT,?_⟩
  intro m i hi h hpow hlo hup
  have hcell := hn m i ((le_max_left _ _).trans hi)
  simpa only [towerSide,zero_add,pow_one] using
    ha m i ((le_max_right _ _).trans hi) 0 le_rfl hcell hpow hlo hup

end SarnakK.Hecke
