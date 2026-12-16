module

public import SarnakK.RaisingBridgeMarkWindow
public import SarnakK.RaisingBridgeSlideError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform room at both ends of a marked window

Only fixed powers of log X enter the sliding displacement and the
total dilation by the ordered prime factors. Both enlarged annuli
therefore have bounds independent of the frequency and of the cell.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

theorem log_room (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℝ, 0 < z → z ≤ (Real.log X)^k → C ≤ X/z := by
  let T := max 1 C
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (inv_pos.mpr ht)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hx hX
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg (Real.log_pos hX).le _),
    Real.norm_of_nonneg (zero_lt_one.trans hX).le] at hx
  intro z hz hle
  exact (le_max_right 1 C).trans ((le_div_iff₀ hz).mpr
    ((mul_le_mul_of_nonneg_left (hle.trans hx) ht.le).trans_eq (mul_inv_cancel_left₀ ht.ne' _)))

variable {a b B J i u H n : ℕ} {X : ℝ}

theorem MarkedWindow.large_index (h : MarkedWindow a b B J i u H X) (hb : 1 < b)
    (hn : ((2^(2^(n+1) : ℕ) : ℕ) : ℝ) ≤ X) : n ≤ u := by
  have ht : (2^n : ℝ) ≤ Real.log X := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hn)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    exact le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^n)
      (by linarith only [Real.log_two_gt_d9] : 1 ≤ 2*Real.log 2)) (le_of_eq (by ring))
  have hle := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ht
  have h₁ := (ht.trans (le_self_pow₀ hle (by omega : b ≠ 0))).trans h.large_lower
  exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℝ))).mp h₁

theorem MarkedWindow.separated (h : MarkedWindow a b B J i u H X)
    (hb : 1 < b) (hx : 1 < Real.log X) : i < u := by
  have hp : (2^i : ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans h.small_upper
  have ht : Real.log X < (Real.log X)^b := by
    simpa only [pow_one] using (pow_lt_pow_right₀ hx hb)
  exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < (2:ℝ))).mp
    ((hp.trans_lt ht).trans_le h.large_lower)

set_option maxHeartbeats 1100000 in
theorem mark_room (e : Coordinates K) {L : ℝ} (hL : 1 < L) (B J : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℝ in atTop, 0 < X ∧ 1 < Real.log X ∧
      ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
        (∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X) ∧
        harmonicMoment (annulus K (4*(2^J*L)) (X/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ)))
          (fun _ => 1) ≤ M := by
  have hl := zero_lt_one.trans hL
  have hw : 1 < 4*(2^J*L) := by
    linarith only [hL,le_mul_of_one_le_left hl.le (one_le_pow₀ (n := J) (by norm_num : 1 ≤ (2:ℝ)))]
  obtain ⟨R,hR,hb⟩ := annulus_harmonic_bound e hw
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hb.and (slide_inside e hL))
  refine ⟨R^2,by positivity,?_⟩
  filter_upwards [log_room T J,log_room T (J+B),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hh ht hx hl'
  refine ⟨hx,hl',?_⟩
  intro a b i u H h
  have hp : (2^i : ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans h.small_upper
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) h.side_lower
  constructor
  · have hs := (hT _ (hh _ hH h.side_upper)).2 _ (Nat.cast_pos.mp hH)
    rw [mul_div_cancel₀ _ hH.ne'] at hs
    exact hs
  refine (hT _ ?_).1
  rw [div_div]
  refine ht _ (by positivity) ?_
  push_cast
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp J) h.large_upper (by positivity)
    (pow_nonneg (zero_lt_one.trans hl').le _)

end SarnakK.PrimeTransfer
