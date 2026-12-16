module

public import SarnakK.HeckeBridgeMeshIteration
public import SarnakK.HeckeBridgeSupplyRate
public import SarnakK.TowerMargin
public import SarnakK.RaisingBridgeProfiles

/-!
# Shrinking subwindows that fit every return in a jump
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

open Frequency

def marginNumber (j m : ℕ) := (2*m+1)*(j+1)*(j+2)

theorem marginNumber_rate {n : ℕ → ℕ} (hn : TowerBound n) :
    TowerBound (fun j => marginNumber j (n j)) :=
  ((((TowerBound.const 2).mul hn).add (.const 1)).mul (TowerBound.index.add (.const 1))).mul
    (TowerBound.index.add (.const 2))

theorem return_room {L : ℝ} (hL : 1 < L) (j m : ℕ) :
    returnWidth (meshWidth L j) (stepMargin (marginNumber j m)) m ≤ meshWidth L (j+1) := by
  let r := marginNumber j m
  let u := (4*((3*r+1:ℕ):ℝ))⁻¹
  let x := (↑(6*m:ℕ):ℝ)*u
  let b := ((j:ℝ)+1)*((j:ℝ)+2)
  have hx : 0 ≤ x := by unfold x u; positivity
  have hg : x*(3*b) ≤ 1 := by
    unfold x u
    rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    unfold b r marginNumber
    push_cast
    ring_nf
    linarith [show 0 ≤ (j:ℝ)^2 by positivity,
      show 0 ≤ (j:ℝ)*(m:ℝ) by positivity,show 0 ≤ (j:ℝ)^2*(m:ℝ) by positivity]
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hx' : x < 1 := by nlinarith
  have ha : stepMargin r ≤ Real.exp u := by
    change 1+u ≤ _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hpow : (stepMargin r ^ 6)^m ≤ 1/(1-x) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (zero_lt_one.trans (stepMargin_gt r)).le ha _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_bound_div_one_sub_of_interval hx hx'
  have hl := zero_lt_one.trans hL
  have hm := zero_lt_one.trans (meshWidth_bounds hL j).1
  refine (mul_le_mul_of_nonneg_right hpow hm.le).trans ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (sub_pos.mpr hx')]
  have hb' := zero_lt_one.trans_le hb
  have hgap : meshWidth L (j+1)-meshWidth L j = L/b := by
    unfold meshWidth b
    rw [Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1 = j+2 by ring]
    field_simp
    ring
  have hcost : x * meshWidth L (j+1) ≤ L/b := by
    apply (mul_le_mul_of_nonneg_left (meshWidth_bounds hL (j+1)).2.2.le hx).trans
    rw [le_div_iff₀ hb']
    exact (show x*(3*L)*b = x*(3*b)*L by ring).trans_le
      (mul_le_of_le_one_left hl.le hg)
  linarith only [hcost,hgap]

theorem BallSupply.narrow_at (A : BallSupply K) (hm : MitsuiBalls K)
    {a : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) :
    ∃ H : BallSupply K, H.r = min ((a-1)/2) A.r ∧ H.r ≤ A.r ∧
      ∀ n, H.T n ⊆ annulus K a n := by
  obtain ⟨H,hH,_⟩ := A.shrink hm (lt_min (half_pos (sub_pos.mpr ha)) A.pos)
    (min_le_right _ _)
  refine ⟨H,hH,hH.le.trans (min_le_right _ _),?_⟩
  intro n p hp
  obtain ⟨hn,_,hball⟩ := (H.full n p).mp hp
  have hd := (Metric.mem_ball.mp hball).le.trans (hH.le.trans (min_le_left _ _))
  refine mem_annulus.mpr fun φ => ?_
  have hu := place_norm_shift (InfinitePlace.mk φ) (((n:ℝ)⁻¹) • arch K p) 1
  have hl := place_norm_shift (InfinitePlace.mk φ) 1 (((n:ℝ)⁻¹) • arch K p)
  rw [map_one,place_norm_scaled hn] at hu
  rw [map_one,place_norm_scaled hn,dist_comm] at hl
  have ha' := zero_lt_one.trans ha
  have hn' : (0:ℝ) < n := by positivity
  have he : 1/a ≤ 1-(a-1)/2 := by
    rw [div_le_iff₀ ha']
    nlinarith
  have hq : 1/a ≤ ‖φ (p : K)‖ / n := by linarith only [he,hl,hd]
  have ht := (le_div_iff₀ hn').mp hq
  rw [div_mul_eq_mul_div,one_mul] at ht
  exact ⟨ht,(div_le_iff₀ hn').mp (by linarith only [hu,hd,ha])⟩

theorem BallSupply.narrow_rate (A : BallSupply K) (hm : MitsuiBalls K)
    (hq : QuantitativeBalls K) {n : ℕ → ℕ} (hn : TowerBound n) :
    ∃ H : ℕ → BallSupply K, (∀ j, (H j).r ≤ A.r) ∧ BallSupply.ControlledSupply H ∧
      ∀ j l, (H j).T l ⊆ annulus K (stepMargin (marginNumber j (n j))) l := by
  choose H hH hs hw using fun j => A.narrow_at hm (stepMargin_gt (marginNumber j (n j)))
    (stepMargin_le _)
  refine ⟨H,hs,hq H ?_,hw⟩
  simpa only [hH] using
    (stepMargin_radius (marginNumber_rate hn)).inv_min (RealTowerBound.const A.r⁻¹)

end SarnakK.Hecke
