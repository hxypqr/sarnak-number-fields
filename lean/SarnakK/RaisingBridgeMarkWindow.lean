module

public import SarnakK.RaisingBridgeMarkRange

/-!
# Prime and length ranges for the marked estimate

All powers here are integral. The small prime radius lies between a
fixed positive power of log X and its square root. The large prime
radius may start above any prescribed integral power of log X.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

structure MarkedWindow (a b B C i u H : ℕ) (X : ℝ) : Prop where
  small_lower : Real.log X ≤ (2^i : ℝ)^a
  small_upper : (2^i : ℝ)^2 ≤ Real.log X
  large_lower : (Real.log X)^b ≤ (2^u : ℝ)
  large_upper : (2^u : ℝ) ≤ (Real.log X)^B
  side_lower : (2^u : ℝ)^20 ≤ H
  side_upper : (H : ℝ) ≤ (Real.log X)^C

variable {D t i u h a b B J : ℕ} {X : ℝ}

set_option maxHeartbeats 1000000 in
theorem mark_window (hB : a*b ≤ B) (hJ : 2 ≤ J) (hj : D*B*20 ≤ J-1)
    (hi : i ∈ Finset.Ico t (D*t)) (hu : u ∈ Finset.Ico (B*t) (D*(B*t)))
    (hh : 0 < h) (hh' : h ≤ 2^t) (hl : (2^(D*t) : ℝ)^2 ≤ Real.log X)
    (hx : Real.log X ≤ (2^t : ℝ)^a) :
    MarkedWindow a b B J i u (towerSide i h (J-1)) X := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hu₁,hu₂⟩ := Finset.mem_Ico.mp hu
  have ht : 1 ≤ (2:ℝ) := by norm_num
  have hbase : (2^(D*t) : ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ ht) (by decide : 2 ≠ 0)).trans hl
  have hlog : 0 ≤ Real.log X := le_trans (by positivity) hl
  refine ⟨hx.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht hi₁) _),
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht hi₂.le) _).trans hl,
    (pow_le_pow_left₀ hlog hx _).trans ?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_mul]
    refine pow_le_pow_right₀ ht (le_trans ?_ hu₁)
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right t hB)
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hbase B)
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (hu₂.le.trans_eq (by ring))
  · rw [towerSide,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hh : 1 ≤ (h : ℝ)))
    rw [← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ ht
    have hm := Nat.mul_le_mul_right 20 hu₂.le
    have hn := Nat.mul_le_mul_right t hj
    have ho := Nat.mul_le_mul_right (J-1) hi₁
    linarith only [hm,hn,ho]
  refine (Nat.cast_le.mpr (tower_side_cap hJ hi₁ hh')).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ ht hi₂.le).trans hbase) _

theorem mark_mass {A : BallSupply K} {P : Finset (𝓞 K)} {ξ c : ℝ}
    (hD : 1 < D) (hc : 0 < c) (ht : 1 ≤ t) (hs : D/c ≤ (t:ℝ))
    (hi : i ∈ Finset.Ico t (D*t)) (hP : A.Cell i ξ c P)
    (hl : (2^(D*t) : ℝ)^2 ≤ Real.log X) :
    1 ≤ (Real.log (Real.log X))^5 * realMass P := by
  have h₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hu : (i:ℝ)+1 ≤ D*(t:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2
  have h₂ : (i:ℝ)+1 ≤ (t:ℝ)^2*c := by
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hs) (Nat.cast_nonneg t)]
  have ht' := marked_double_log hD hl
  have h₃ := (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 5)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg t) ht' 5)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP.2.2.1
    ((show 0 ≤ (t:ℝ)^2 by positivity).trans h₃))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact h₂.trans (mul_le_mul_of_nonneg_right h₃ hc.le)

end SarnakK.PrimeTransfer
