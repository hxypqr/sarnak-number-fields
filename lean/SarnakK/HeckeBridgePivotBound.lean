module

public import SarnakK.HeckeBridgeScaledTime
public import SarnakK.HeckeBridgeNormalizeTest

/-!
# The pivot of a normalized cube stays on the lower scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

variable {P : Finset (𝓞 K)} {N u : ℕ} {a : ↥P} {r : PrimeAlphabet P a}

theorem origin_mem (e : Coordinates K) (P : Finset (𝓞 K)) (a : ↥P) (r : PrimeAlphabet P a)
    (hN : 0 < N) : origin e N P a r ∈ cube e N := by
  unfold origin rowOrigin
  split
  · exact Subtype.property _
  rw [mem_cube_coords]
  intro j
  simp [hN]

theorem address_bound (hp : a.val ≠ 0) (hn : 0 < n) (hh : 0 < h) (hr : 0 ≤ R)
    (hi : ∀ x : V, (n:ℝ)*‖x‖ ≤ R * ‖timeMul e a.val x‖)
    (v : Slice (cubeClasses e P (n*h)) a r) :
    ‖rawTime e (address e (n*h) P a r v)‖ ≤ 2*R*h := by
  have he := site_address hp v
  let b := origin e (n*h) P a r
  have hx : rawTime e (address e (n*h) P a r v) = unscale e b hp v.val.val := by
    apply timeMul_injective e hp
    rw [timeMul_raw,timeMul_unscale,← he,site,add_sub_cancel_left]
  rw [hx]
  exact unscale_bound hp hn hr hi (origin_mem e P a r (Nat.mul_pos hn hh)) v.val.property

theorem pivot_bound (hp : a.val ≠ 0) (hn : 0 < n) (hh : 0 < h) (hr : 0 ≤ R)
    (hi : ∀ x : V, (n:ℝ)*‖x‖ ≤ R * ‖timeMul e a.val x‖)
    (v : Slice (cubeClasses e P (n*h)) a r) (hq : q ≤ u) :
    ‖rawTime e (pivot e (address e (n*h) P a r v) q)‖ ≤ (2*R+u)*h := by
  have h₁ : PositiveBox e 1 (firstPoint e) := by
    intro j
    simp [firstPoint]
  have h₂ : ‖rawTime e (firstPoint e)‖ ≤ 1 := by simpa using h₁.raw
  rw [pivot,map_sub,← timeMul_raw,timeMul_natCast]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg q),add_mul]
  exact add_le_add (address_bound hp hn hh hr hi v)
    (mul_le_mul (Nat.cast_le.mpr hq) (h₂.trans (by exact_mod_cast hh))
      (norm_nonneg _) (Nat.cast_nonneg _))

theorem enlarged_box (hq : 0 < q) (h : (n:ℝ) ≤ D*L)
    (hb : ‖rawTime e b‖ ≤ R*n) {x : 𝓞 K} (hx : ‖rawTime e x‖ ≤ n)
    (hr : 0 ≤ R) :
    ‖unscale e b (Nat.cast_ne_zero.mpr hq.ne' : (q:𝓞 K) ≠ 0) x‖ ≤ (1+R)*D*L := by
  refine (unscale_nat e hq x b).trans ((add_le_add hx hb).trans ?_)
  rw [← one_add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
