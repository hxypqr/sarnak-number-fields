module

public import SarnakK.TowerMargin
public import SarnakK.RaisingBridgeTowerGeometry

/-!
# A common volume constant and an explicit threshold for all levels
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


variable {K : Type} [Field K] [NumberField K] {L : ℝ} {H : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem tower_geometry_rate (e : Coordinates K) (J : ℕ) (hL : 1 < L)
    (hH : TowerBound H) :
    ∃ b : ℝ, 0 < b ∧ ∃ Y₀ : ℕ → ℝ, RealTowerBound Y₀ ∧
      ∀ m Y, Y₀ m ≤ Y → TowerGeometry e J (H m) L (stepMargin (H m)) b Y := by
  have hR : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  obtain ⟨b,hb,hfill⟩ := filled_shapes e hR (show 1 < 8*L by linarith)
  obtain ⟨B,hB,hcap⟩ := cube_embedding_cap e
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hfill.and (eventually_gt_atTop (0:ℝ)))
  let F := B*(2^J * (2^3*(8*L)))
  have hp (m) : 0 < 1-1/stepMargin (H m) := by
    have ha := stepMargin_gt (H m)
    exact sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans ha)).mpr (by simpa))
  refine ⟨b,hb,fun m => max Z (F/(1-1/stepMargin (H m))),
    (RealTowerBound.const Z).maximum ((RealTowerBound.const F).div
      (stepMargin_grid hH) (fun m => (hp m).le)),?_⟩
  intro m Y hy
  obtain ⟨hfill',hpos⟩ := hZ _ ((le_max_left _ _).trans hy)
  have ha := stepMargin_gt (H m)
  have hw := stepMargin_room hL (H m)
  have hw' (n : ℕ) (hn : n ≤ H m) : towerWidth L (stepMargin (H m)) n ≤ 8*L :=
    (le_mul_of_one_le_left (zero_le_two.trans (towerWidth_large hL ha n)) ha.le).trans (hw n hn)
  refine ⟨hL,ha,hpos,hw,?_,?_⟩
  · intro n hn
    have hbound {W : ℝ} (h : W ≤ 2^3*(8*L)) :
        B*(2^J*W)/(1-1/stepMargin (H m)) ≤ Y :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (by positivity)) hB.le)
        (hp m).le).trans ((le_max_right Z (F/(1-1/stepMargin (H m)))).trans hy)
    exact shape_edges_at e ha (by positivity)
      (one_lt_two.trans_le (towerWidth_large hL ha n)) hcap hpos
      (hbound ((hw' n hn).trans (by linarith)))
      (hbound (mul_le_mul (pow_le_pow_left₀ (zero_lt_one.trans ha).le
        (stepMargin_le (H m)) _) (hw' n hn) (zero_le_two.trans (towerWidth_large hL ha n))
          (by norm_num)))
  intro r hr n hn j hj
  exact hfill' (hr.power hj) (towerWidth_large hL ha n) (hw' n hn)

end SarnakK.PrimeTransfer
