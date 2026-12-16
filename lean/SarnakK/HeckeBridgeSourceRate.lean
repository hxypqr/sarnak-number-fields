module

public import SarnakK.HeckeBridgeShortRate
public import SarnakK.HeckeBridgeFitRate
public import SarnakK.TowerFinite

/-!
# A single cost for all levels of all short jumps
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

variable {A : BallSupply K} {e : Coordinates K} {L : ℝ} {S : Set (𝓞 K → ℂ)}

theorem residual_rate (c : ℝ) {n : ℕ → ℕ} (hn : TowerBound n) :
    RealTowerBound (fun m => residualCost c 1 (n m)) :=
  (RealTowerBound.const 1).mul
    ((RealTowerBound.const (1+c^2)).variable_pow (fun _ => by positivity) hn)
    (fun _ => by positivity)

set_option maxHeartbeats 3500000 in
theorem source_rate (hm : MitsuiBalls K) (hq : QuantitativeBalls K)
    (model : CutModel e S) (apx : TowerCellCutApproximation A e S) (hL : 1 < L) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ → ℕ}, TowerBound n →
      ∃ s : ℕ → JumpSource A, (∀ j, (s j).c = c) ∧
      BallSupply.ControlledSupply (fun j => (s j).H) ∧
      RealTowerBound (fun j => (s j).G) ∧ LayerRate s e S L n := by
  obtain ⟨b,hb,hgeom⟩ := return_room_rate e hL
  obtain ⟨c,R,hc,hR,hr⟩ := short_return_rate model apx hL hb
  have hc' := zero_lt_one.trans_le hc
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨H,hsub,hs,hnarrow⟩ := A.narrow_rate hm hq hn
  let a (m) := stepMargin (marginNumber m (n m))
  have ha (m) : 1 < a m := stepMargin_gt _
  let G (m) := c*residualCost c 1 (n m)*R
  have hG (m) : 0 ≤ G m := by unfold G residualCost; positivity
  have hG' : RealTowerBound G := ((RealTowerBound.const c).mul (residual_rate c hn)
    (fun _ => by unfold residualCost; positivity)).mul (.const R) (fun _ => hR.le)
  let s (m : ℕ) : JumpSource A := ⟨H m,hsub m,c,G m,hc'.le,hG m⟩
  refine ⟨s,fun _ => rfl,hs,hG',?_⟩
  intro k hk ε he he'
  have hall : TowerEventually (fun m i => ∀ j ≤ n m, j < n m →
      ∀ {h : ℕ} {Y : ℝ}, ShortScale K i h Y →
      ShortReturn e S (H m) (returnCuts K (k m) j) i h
        (returnWidth (meshWidth L m) (a m) j) (a m) Y (residualCost c 1 j) c (G m) (ε m)) := by
    apply TowerEventually.below
    intro j hj
    have hj' := hn.mono hj
    have hk' : TowerBound (fun m => returnCuts K (k m) (j m)) :=
      hk.add (hj'.mul (.const _))
    have hu (m) : 0 < residualCost c 1 (j m) := by unfold residualCost; positivity
    have hle (m) : c*residualCost c 1 (j m)*R ≤ G m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (residual_mono zero_le_one (hj m)) hc'.le) hR.le
    apply ((hgeom hn).and (hr hsub hs hk' hu (residual_rate c hj') hle he he')).mono
    intro m i hi hlt h Y hscale
    have hw := (meshWidth_bounds hL m).1
    refine hi.2 hscale (hi.1 Y hscale.large) (stepMargin_le _) (hnarrow m)
      (returnWidth_large hw (ha m) _) ?_
    rw [← returnWidth_succ]
    exact (returnWidth_mono (zero_lt_one.trans hw) (ha m) hlt).trans
      ((return_room hL m (n m)).trans (meshWidth_bounds hL (m+1)).2.2.le)
  apply hall.mono
  intro m i hi h ℓ Y scale hℓ
  have hy := (Real.exp_pos _).trans_le scale.large
  have hh : 0 < h := lt_of_lt_of_le (by positivity) scale.lower
  exact layer_pass_of_returns (meshWidth_bounds hL m).1 (ha m) (return_room hL m (n m))
    hy hh hℓ (fun j hj => hi j hj.le hj scale)

end SarnakK.Hecke
