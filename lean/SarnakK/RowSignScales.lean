module

public import SarnakK.WalkGraph
public import SarnakK.RaisingBridgeMarkRoom

/-!
# Physical room for the lifting rounds throughout a marked window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {a b B J i u H v D w p : ℕ} {X Y α γ : ℝ}

def rounds (X : ℝ) := ⌈(Real.log X)^2⌉₊

def demand (D p w : ℕ) (X : ℝ) := ((D:ℝ)^p*((rounds X:ℝ)+1))^w

theorem rounds_log (h : 2 ≤ Real.log X) : (rounds X:ℝ)+1 ≤ (Real.log X)^3 := by
  have h₁ := (Nat.ceil_lt_add_one (sq_nonneg (Real.log X))).le
  unfold rounds
  nlinarith only [h₁,h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2,
    mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log X))]

theorem demand_log (hx : 2 ≤ Real.log X) (hw : MarkedWindow a b B J i u H X)
    (hd : D^p ≤ 2^i) (w : ℕ) : demand D p w X ≤ (Real.log X)^(4*w) := by
  have ht : (D:ℝ)^p ≤ (2:ℝ)^i := by exact_mod_cast hd
  have hh := (le_self_pow₀ (one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 2))
    (by decide : 2 ≠ 0)).trans hw.small_upper
  rw [pow_mul,demand]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 4 = 3+1 from rfl,pow_succ']
  exact mul_le_mul (ht.trans hh) (rounds_log hx) (by positivity) (by positivity)

theorem log_volume (J w : ℕ) {v : ℕ} (hv : 0 < v) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (Real.log X)^J →
      (Real.log X)^(4*w) ≤ X/((v*H:ℕ):ℝ) := by
  filter_upwards [log_room v (4*w+J),Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with X hx hp
  intro H hH hu
  have hh := hx _ (by positivity) (le_refl ((Real.log X)^(4*w+J)))
  rw [le_div_iff₀ (by positivity),pow_add] at hh
  rw [le_div_iff₀ (by positivity),Nat.cast_mul]
  calc
    _ ≤ (Real.log X)^(4*w)*((v:ℝ)*(Real.log X)^J) := by gcongr
    _ ≤ _ := by linarith only [hh]

theorem demand_error {M : ℝ} (hm : 0 < M) (hl : 1 ≤ Real.log X)
    (hma : M ≤ (Real.log X)^(4*w))
    (hb : (4*w+1)*20 ≤ b) (hw : MarkedWindow a b B J i u H X)
    (ha : 0 < α) (hg : 0 < γ) (hy : 0 < Y) (hconst : 64*γ/α ≤ Real.log X) :
    (1/(α*Y))*(2*(2*primeError (2^u))^2)*(γ*Y) ≤ M⁻¹ := by
  let z := (Real.log X)^(4*w+1)
  have hz : 0 < z := by unfold z; positivity
  have hx : Real.log X ≤ z := le_self_pow₀ hl (Nat.succ_ne_zero _)
  have hq : z^20 ≤ ((2^u:ℕ):ℝ) := by
    unfold z
    rw [← pow_mul]
    push_cast
    exact (pow_le_pow_right₀ hl hb).trans hw.large_lower
  have hi : 1 ≤ M⁻¹*z :=
    (one_le_inv_mul₀ hm).mpr (hma.trans (pow_le_pow_right₀ hl (Nat.le_succ _)))
  have h := joint_error_small ha hg hy hz (hconst.trans hx) hq hi
  linarith only [h,inv_pos.mpr hm]

end SarnakK.SimLift
