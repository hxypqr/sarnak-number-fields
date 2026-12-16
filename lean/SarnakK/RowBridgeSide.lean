module

public import SarnakK.RowBridgeDistances
public import SarnakK.RowBridgeShrink
public import SarnakK.LawEntropyFits

/-!
# Uniform lower bounds over the repeated rounding of rotated windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer EntropyGrid
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {G : RowGeometry e} {A : EntropyState e R U}
    {Z : BallSupply K} {C L : ℕ} {P : Source Z} {W : Mesh K C L}
local notation "dK" => Module.finrank ℚ K
open EntropyScale
variable {u M g : ℝ} {B : Chain P W u} {L₀ : ℕ} {j : ℕ}

def rowSide (L : ℕ) (θ : ℝ) : ℕ → ℕ
  | 0 => L
  | i+1 => shrinkSides (rowSide L θ i) θ

def rowScale (L : ℕ) (θ : ℝ) (j : ℕ) (A : EntropyState e R U) : ℝ :=
  (Fintype.card A.V : ℝ) / (2 * (rowSide L θ j:ℝ) + 1)^dK

theorem rowScale_of_side {θ : ℝ} (s : BalancedWindow G A.toEntropyWindow)
    (hs : s.L = rowSide L₀ θ j) : rowScale L₀ θ j A = s.scale := by
  rw [rowScale,s.count,hs,mul_div_cancel_right₀ _ (by positivity)]

theorem row_shrink (hu : 1 ≤ u) (hj : j ≤ depth u) {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z / (theta dK u)^(3*j) := by
  have ht := zero_lt_one.trans (theta_gt dK hu)
  exact div_le_div_of_nonneg_left hz (by positivity)
    ((pow_le_pow_right₀ (theta_gt dK hu).le (Nat.mul_le_mul_left 3 hj)).trans
      (theta_cube Module.finrank_pos hu))

theorem row_radius (hu : 1 ≤ u) (hj : j ≤ depth u) {z : ℝ} (hz : 0 ≤ z) :
    z / (theta dK u)^j ∈ Set.Icc (z/2) z := by
  have ht := zero_lt_one.trans (theta_gt dK hu)
  exact ⟨(row_shrink (K := K) hu hj hz).trans
    (div_le_div_of_nonneg_left hz (by positivity)
      (pow_le_pow_right₀ (theta_gt dK hu).le (by omega))),
    div_le_self hz (one_le_pow₀ (theta_gt dK hu).le)⟩

variable (F : B.Fits M g G.C L₀)
include F

set_option maxHeartbeats 900000 in
theorem row_sides_precise (hj : j ≤ depth u) :
    (L₀:ℝ) / theta dK u ^ (3*j) ≤ rowSide L₀ (theta dK u) j ∧
      rowSide L₀ (theta dK u) j ≤ L₀ := by
  have hc : 0 ≤ G.C := (by norm_num : (0:ℝ) ≤ 2).trans G.large
  have ht := theta_gt dK B.one
  induction j with
  | zero => simp [rowSide]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨hl,hr⟩ := ih hj'
    have hl' := (row_shrink (K := K) B.one hj' (Nat.cast_nonneg _)).trans hl
    obtain ⟨ha,hb,_⟩ := shrinkSides.bounds hc ht (theta_le Module.finrank_pos B.one)
      (F.width.trans (mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr ht.le)))
    rw [rowSide,Nat.mul_succ,pow_add,← div_div]
    exact ⟨(div_le_div_of_nonneg_right hl (by positivity)).trans hb,ha.trans hr⟩

theorem row_sides (hj : j ≤ depth u) :
    (rowSide L₀ (theta dK u) j : ℝ) ∈ Set.Icc ((L₀:ℝ) / 2) L₀ := by
  obtain ⟨hl,hr⟩ := row_sides_precise F hj
  exact ⟨(row_shrink (K := K) B.one hj (Nat.cast_nonneg _)).trans hl,Nat.cast_le.mpr hr⟩

end SarnakK.OrdinaryLaw
