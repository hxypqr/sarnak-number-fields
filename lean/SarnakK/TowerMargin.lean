module

public import SarnakK.TowerCosts
public import SarnakK.RaisingBridgeTowerBase

/-!
# An explicit angular radius for every amplification depth
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


def stepMargin (H : ℕ) : ℝ := 1 + (4 * ((3*H+1 : ℕ) : ℝ))⁻¹

theorem stepMargin_gt (H : ℕ) : 1 < stepMargin H := by
  unfold stepMargin
  exact lt_add_of_pos_right _ (by positivity)

theorem stepMargin_le (H : ℕ) : stepMargin H ≤ 2 := by
  have h : (1:ℝ) ≤ ↑(3*H+1:ℕ) := by exact_mod_cast Nat.succ_pos _
  have hh : (4 * ((3*H+1:ℕ):ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  unfold stepMargin
  linarith

theorem stepMargin_room {L : ℝ} (hL : 1 < L) (H : ℕ) :
    ∀ n ≤ H, stepMargin H*towerWidth L (stepMargin H) n ≤ 8*L := by
  let N := 3*H+1
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  let u := (4*(N:ℝ))⁻¹
  have hu : stepMargin H ≤ Real.exp u := by
    change 1+u ≤ _
    rw [add_comm]
    exact Real.add_one_le_exp u
  have hp := pow_le_pow_left₀ (zero_lt_one.trans (stepMargin_gt H)).le hu N
  rw [← Real.exp_nat_mul,show (N:ℝ)*u = 1/4 by unfold u; field_simp] at hp
  have hx : (stepMargin H)^N ≤ 4/3 := hp.trans (by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/4 < 1)).trans
    norm_num)
  intro n h
  apply (mul_le_mul_of_nonneg_left (towerWidth_mono hL (stepMargin_gt H) h)
    (zero_lt_one.trans (stepMargin_gt H)).le).trans
  rw [towerWidth,← mul_assoc,← pow_mul,← pow_succ']
  exact (mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 6*L)).trans_eq (by ring)

variable {H : ℕ → ℕ}

theorem stepMargin_cost (h : TowerBound H) :
    RealTowerBound (fun m => 4 * ((3*H m+1 : ℕ) : ℝ)) :=
  (RealTowerBound.const 4).mul (((TowerBound.const 3).mul h).add (.const 1)).real
    (fun _ => Nat.cast_nonneg _)

theorem stepMargin_radius (h : TowerBound H) :
    RealTowerBound (fun m => ((stepMargin (H m)-1)/2)⁻¹) := by
  simp only [stepMargin,add_sub_cancel_left]
  apply RealTowerBound.inv_half
  simpa only [inv_inv] using stepMargin_cost h

theorem stepMargin_grid (h : TowerBound H) :
    RealTowerBound (fun m => (1-1/stepMargin (H m))⁻¹) := by
  apply ((RealTowerBound.const 1).add (stepMargin_cost h)).mono
  intro m
  let x := 4 * ((3*H m+1 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  change (1-1/(1+x⁻¹))⁻¹ ≤ 1+x
  exact le_of_eq (by field_simp; ring)

end SarnakK.PrimeTransfer
