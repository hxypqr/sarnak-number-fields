module

public import SarnakK.HeckeBridgeInverseMultiplier
public import SarnakK.HeckeBridgePullGrid

/-!
# Time estimates for the inverse affine substitution at the full scale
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

theorem unscale_bound (hp : p ≠ 0) (hn : 0 < n) (hr : 0 ≤ R)
    (hi : ∀ x : V, (n:ℝ)*‖x‖ ≤ R * ‖timeMul e p x‖)
    (hb : b ∈ cube e (n*h)) {a : 𝓞 K} (ha : a ∈ cube e (n*h)) :
    ‖unscale e b hp a‖ ≤ 2*R*h := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  refine (hi _).trans ?_
  rw [timeMul_unscale,map_sub]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (cube_raw e ha) (cube_raw e hb))) hr).trans_eq ?_
  push_cast
  ring

theorem raw_distance (e : Coordinates K) (hn : 0 < n) (a b : 𝓞 K) :
    ‖rawTime e a - rawTime e b‖ = n * ‖pt e n a - pt e n b‖ := by
  have he (x : 𝓞 K) : pt e n x = (n:ℝ)⁻¹ • rawTime e x := by
    funext j
    change (e x j:ℝ) / n = (n:ℝ)⁻¹ * (e x j:ℝ)
    rw [div_eq_inv_mul]
  rw [he,he,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    mul_inv_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem unscale_distance (hp : p ≠ 0) (hn : 0 < n) (hh : 0 < h)
    (hi : ∀ x : V, (n:ℝ)*‖x‖ ≤ R * ‖timeMul e p x‖) (a c : 𝓞 K) :
    ‖unscale e b hp a - unscale e b hp c‖ / h ≤
      R * ‖pt e (n*h:ℕ) a - pt e (n*h:ℕ) c‖ := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < h)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  refine (hi _).trans_eq ?_
  rw [map_sub,timeMul_unscale,timeMul_unscale,map_sub,map_sub,sub_sub_sub_cancel_right,
    raw_distance e (Nat.mul_pos hn hh)]
  push_cast
  ring

theorem unscale_nat (e : Coordinates K) (hq : 0 < q) (a b : 𝓞 K) :
    ‖unscale e b (Nat.cast_ne_zero.mpr hq.ne' : (q:𝓞 K) ≠ 0) a‖ ≤
      ‖rawTime e a‖ + ‖rawTime e b‖ := by
  have hp : (q:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have h := congrArg norm (timeMul_unscale hp e b a)
  rw [timeMul_natCast,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),map_sub] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hq').trans (h.trans_le (norm_sub_le _ _))

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
