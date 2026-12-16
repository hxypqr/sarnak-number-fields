module

public import SarnakK.MarkWaveLawGrowth
public import SarnakK.MarkWaveArithmetic

/-!
# Quantitative continuity of left translation in the flag metric
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting
open scoped Classical BigOperators

def reach (k s R : ℕ) := lawCost k s k * R^s

def stretch (k s R : ℕ) := reach k s (R + reach k s R)

def shiftCost (k s R : ℕ) :=
  conjugateCost k s k + k*stretch k s R*(1 + reach k s R*conjugateCost k s k)

theorem reach_tower {k s R : ℕ → ℕ} (hk : TowerBound k) (hs : TowerBound s) (hr : TowerBound R) :
    TowerBound (fun n => reach (k n) (s n) (R n)) :=
  (polyCost_tower (hk.add hk) hs hk).mul (variable_power hr hs)

theorem shiftCost_tower {k s R : ℕ → ℕ} (hk : TowerBound k) (hs : TowerBound s) (hr : TowerBound R) :
    TowerBound (fun n => shiftCost (k n) (s n) (R n)) := by
  have hc := conjugate_tower hk hs hk
  have ha := reach_tower hk hs hr
  exact hc.add ((hk.mul (reach_tower hk hs (hr.add ha))).mul ((TowerBound.const 1).add (ha.mul hc)))

namespace Lifting.Bundle.Flag

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {s k d R : ℕ} {F : Flag e S d k s} {x y a : G}

theorem card (F : Flag e S d k s) : Fintype.card F.space.I ≤ k := by
  change Fintype.card (F.I ⊕ Fin d) ≤ k
  rw [Fintype.card_sum,Fintype.card_fin]
  exact F.dim

namespace Arithmetic

local notation "X" => F.space.coord
local notation "M" => reach k s R
local notation "C" => MarkWave.conjugateCost k s k

theorem inv_box (h : F.Arithmetic) (hR : 1 ≤ R) (hx : ‖X x‖ ≤ (R:ℝ)) : ‖X (x⁻¹)‖ ≤ (M:ℝ) := by
  simpa only [reach,Nat.cast_mul,Nat.cast_pow] using h.law.inverse F.card
    (show 1 ≤ (R:ℝ) by exact_mod_cast hR) hx

theorem conjugate (h : F.Arithmetic) (hR : 1 ≤ R) (ha : ‖X a‖ ≤ (R:ℝ)) (hx : ‖X x‖ ≤ 1) :
    ‖X (a*x*a⁻¹)‖ ≤ (stretch k s R:ℝ) * ((M:ℝ) * ‖X x‖) := by
  have hh : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hh' : (R:ℝ) ≤ ((R+M:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hu : (M:ℝ) ≤ ((R+M:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_left _ _)
  have h₀ : ‖X 1‖ ≤ (R:ℝ) := by rw [h.law.zero,norm_zero]; positivity
  have hi := (h.inv_box hR ha).trans hu
  have hp : ‖X (a*x)‖ ≤ (M:ℝ) := by
    simpa only [reach,Nat.cast_mul,Nat.cast_pow] using h.law.product F.card hh ha (hx.trans hh)
  have hl := h.law.product_lip F.card hh ha (hx.trans hh) ha h₀ (δ := ‖X x‖)
    (by rw [sub_self,norm_zero]; positivity) (by rw [h.law.zero,sub_zero])
  rw [mul_one] at hl
  have ht := h.law.product_lip F.card (hh.trans hh') (hp.trans hu) hi (ha.trans hh') hi hl
    (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,h.law.zero,sub_zero] at ht
  simpa only [stretch,reach,Nat.cast_mul,Nat.cast_pow] using ht

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem difference (h : F.Arithmetic) (x y : G) : dist x y ≤ k * ‖X (x*y⁻¹)‖ := by
  have he : dist 1 (x*y⁻¹) = dist x y := by
    simpa only [one_mul,inv_mul_cancel_right,inv_mul_cancel,mul_inv_cancel_right] using
      (dist_mul_right (1:G) (x*y⁻¹) y).symm.trans (dist_comm _ _)
  rw [← he]
  exact h.size _

theorem dist_le (h : F.Arithmetic) (hR : 1 ≤ R) (hx : ‖X x‖ ≤ (R:ℝ)) (hy : ‖X y‖ ≤ (R:ℝ)) :
    dist x y ≤ shiftCost k s R * ‖X x-X y‖ := by
  have hh : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hh' : (R:ℝ) ≤ ((R+M:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hu : (M:ℝ) ≤ ((R+M:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_left _ _)
  have hi := (h.inv_box hR hy).trans hu
  have ht := h.law.product_lip F.card (hh.trans hh') (hx.trans hh') hi (hy.trans hh') hi le_rfl
    (by rw [sub_self,norm_zero]; positivity)
  rw [mul_inv_cancel,h.law.zero,sub_zero] at ht
  have ht' : ‖X (x*y⁻¹)‖ ≤ (stretch k s R:ℝ) * ‖X x-X y‖ := by
    simpa only [stretch,reach,Nat.cast_mul,Nat.cast_pow] using ht
  refine (h.difference _ _).trans ((mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + M*C)).trans (Nat.le_add_left _ _))) (norm_nonneg _)

theorem translate (h : F.Arithmetic) (hR : 1 ≤ R) (ha : ‖X a‖ ≤ (R:ℝ)) (x y : G) :
    dist (a*x) (a*y) ≤ shiftCost k s R * dist x y := by
  have hl := h.lower (x*y⁻¹)
  have he : dist 1 (x*y⁻¹) = dist x y := by
    simpa only [one_mul,inv_mul_cancel_right,mul_inv_cancel_right] using
      (dist_mul_right (1:G) (x*y⁻¹) y).symm.trans (dist_comm _ _)
  rw [he] at hl
  by_cases hx : ‖X (x*y⁻¹)‖ ≤ 1
  · rw [min_eq_right hx] at hl
    refine (h.difference _ _).trans ?_
    rw [mul_inv_rev,← mul_assoc,mul_assoc a x]
    have ht := (h.conjugate hR ha hx).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
    have hh : k*stretch k s R*(M*C) ≤ shiftCost k s R :=
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
    simpa only [Nat.cast_mul,mul_assoc] using mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hh : ((k*stretch k s R*(M*C):ℕ):ℝ) ≤ _) (dist_nonneg (x := x) (y := y))
  rw [min_eq_left (le_of_not_ge hx)] at hl
  exact (h.diameter _ _).trans (hl.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right _ _)) dist_nonneg))

end Arithmetic
end Lifting.Bundle.Flag
end SarnakK.PrimeTransfer.MarkWave
