module

public import SarnakK.HeckeBridgeFrozen
public import SarnakK.TowerRanges
public import SarnakK.HeckeBridgeKernel

/-!
# Polynomial costs for extracting a vertical character from a local lift
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

open Vertical

namespace LiftScale

def height (u : ℕ) := u^4 + 2
def gain (u : ℕ) := 3*u*height u
def rays (d u : ℕ) := (u+2*d) * 56^d * gain u
def divisor (d C u : ℕ) := C * rays d u * (2*d*u+1)

theorem height_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun m => height (u m)) :=
  (hu.pow 4).add (TowerBound.const 2)

theorem gain_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun m => gain (u m)) :=
  ((TowerBound.const 3).mul hu).mul (height_tower hu)

theorem divisor_tower (d C : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun m => divisor d C (u m)) :=
  ((TowerBound.const C).mul (((hu.add (TowerBound.const (2*d))).mul
    (TowerBound.const (56^d))).mul (gain_tower hu))).mul
    (((TowerBound.const (2*d)).mul hu).add (TowerBound.const 1))

variable {d C u h : ℕ}

theorem gain_pos (hu : 0 < u) : 0 < gain u := by unfold gain height; positivity

theorem rays_pos (d : ℕ) (hu : 0 < u) : 0 < rays d u := by
  have := gain_pos hu
  unfold rays
  positivity

theorem divisor_pos (d : ℕ) (hc : 0 < C) (hu : 0 < u) : 0 < divisor d C u := by
  have := rays_pos d hu
  unfold divisor
  positivity

theorem vertical_cutoff {A : ℝ} (ha : 0 ≤ A) (hb : A ≤ u) :
    cutoff A (u:ℝ)⁻¹ ≤ height u := by
  have h := cutoff_bound A (u:ℝ)⁻¹
  rw [div_inv_eq_mul] at h
  apply (Nat.cast_le (α := ℝ)).mp
  refine h.trans ((add_le_add_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) 2) _).trans_eq ?_)
  unfold height
  push_cast
  ring

theorem vertical_gain {A : ℝ} (ha : 0 ≤ A) (hb : A ≤ u) (hu : 0 < u) :
    3 * (gain u:ℝ)⁻¹ ≤ (u:ℝ)⁻¹ / (cutoff A (u:ℝ)⁻¹:ℝ) := by
  have h₀ : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have h₁ : (0:ℝ) < cutoff A (u:ℝ)⁻¹ := Nat.cast_pos.mpr (cutoff_pos _ _)
  have h₂ : (0:ℝ) < height u := h₁.trans_le (Nat.cast_le.mpr (vertical_cutoff ha hb))
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    h₁ (Nat.cast_le.mpr (vertical_cutoff ha hb)))
  unfold gain
  push_cast
  field_simp
  exact le_rfl

theorem boundary (d : ℕ) (hu : 0 < u) :
    ((u+2*d:ℕ):ℝ) * 56^d ≤ (rays d u:ℝ) * (gain u:ℝ)⁻¹ := by
  have hg : (0:ℝ) < gain u := Nat.cast_pos.mpr (gain_pos hu)
  rw [rays,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_inv_cancel₀ hg.ne',mul_one]
  norm_num

theorem variation (d : ℕ) (hu : 0 < u) : (u:ℝ) ≤ (rays d u:ℝ) * (gain u:ℝ)⁻¹ := by
  refine le_trans ?_ (boundary d hu)
  exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))

theorem slide_size (hL : 0 < L) (hq : q ≤ u)
    (hm : divisor d C u * L ≤ h) :
    C * (rays d u * spacing d q L) ≤ h := by
  have hs : spacing d q L ≤ (2*d*u+1) * L := by
    rw [spacing,add_mul,one_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L
      (Nat.mul_le_mul_left d hq))).trans_eq (by ring)) hL
  exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_left (rays d u) hs)).trans
    (by simpa only [divisor,mul_assoc] using hm)

theorem slide_cost {n : ℕ} (hC : ‖timeMul e p‖ ≤ (C:ℝ)*n) (hL : 0 < L)
    (hq : q ≤ u) (hm : divisor dK C u * L ≤ h) :
    ‖timeMul e p‖ * ((rays dK u * spacing dK q L:ℕ):ℝ) ≤ ((n*h:ℕ):ℝ) := by
  refine (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm (C:ℝ),mul_assoc,Nat.cast_mul n,← Nat.cast_mul C]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (slide_size hL hq hm)) (Nat.cast_nonneg _)

end LiftScale
end SarnakK.PrimeTransfer.MarkWave
