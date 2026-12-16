module

public import SarnakK.KaiKBallCompare

/-!
# Uniform control of the error for arbitrarily small radii
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K


namespace BallSieve.Frame

variable {e : Coordinates K} (B : Frame e) {n H : ℕ} {r : ℝ}

def shell (d : ℕ) : ℝ := 2*d*3^(d-1)

theorem shell_nonneg (d : ℕ) : 0 ≤ shell d := by unfold shell; positivity

theorem shell_bound (d : ℕ) {r x t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 3) (h : |x-r| ≤ 2*t) :
    |x^d-r^d| ≤ shell d * t := by
  have hm : max |x| |r| ≤ 3 := by rw [abs_of_nonneg hx,abs_of_nonneg hr]; exact max_le hx' (by linarith)
  have ht : 0 ≤ 2*t := (abs_nonneg _).trans h
  refine (abs_pow_sub_pow_le ..).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d))
    (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)).trans_eq ?_
  unfold shell
  ring

def factor (K : Type) [Field K] [NumberField K] := (dedekindZeta_residue K)⁻¹

def coeff := B.unitVol * factor K

theorem coeff_pos : 0 < B.coeff :=
  mul_pos B.vol_pos (inv_pos.mpr (dedekindZeta_residue_pos K))

theorem total_error (hn : 0 < n) (hH : 1 ≤ H) (hw : B.width n H ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) {E : ℝ}
    (h : ∀ s : ℝ, s ≤ 2 →
      |B.smoothedSum n H s -
        (B.points n s).card * ((centredBox e H).card * (dedekindZeta_residue K)⁻¹)| ≤
        E * (centredBox e H).card) :
    |B.sum n r - (n:ℝ)^dK * B.coeff * r^dK| ≤
      E + (n:ℝ)^dK * B.coeff * shell dK * B.width n H := by
  let t := B.width n H
  have ht := B.width_nonneg n H
  change 0 ≤ t at ht
  change t ≤ 1 at hw
  have hl := (abs_le.mp (shell_bound dK (t:=t) hr.le hr' (le_max_right (r-2*t) 0)
    (max_le (by linarith) (by norm_num)) (by
      rw [abs_le]
      have hl := le_max_left (r-2*t) 0
      have hu : max (r-2*t) 0 ≤ r := max_le (by linarith) hr.le
      constructor <;> linarith))).1
  have hu := (abs_le.mp (shell_bound dK (t:=t) hr.le hr' (by linarith : 0 ≤ r+2*t)
    (by linarith) (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]))).2
  obtain ⟨h₁,h₂⟩ := B.sandwich hn hH hw hr hr'
  obtain ⟨h₃,h₄⟩ := B.smooth_bounds hn hr' hw h
  have hz : 0 ≤ (dedekindZeta_residue K)⁻¹ := (inv_pos.mpr (dedekindZeta_residue_pos K)).le
  have hp : 0 ≤ (n:ℝ)^dK * B.coeff := mul_nonneg (by positivity) B.coeff_pos.le
  have ha := mul_le_mul_of_nonneg_left hl hp
  have hb := mul_le_mul_of_nonneg_left hu hp
  unfold coeff factor at ha hb ⊢
  unfold t at ha hb
  apply abs_le.mpr
  constructor
  · linarith only [ha,h₃,mul_le_mul_of_nonneg_right h₁ hz]
  linarith only [hb,h₄,mul_le_mul_of_nonneg_right h₂ hz]

end BallSieve.Frame
end SarnakK.PrimeClasses.Kai
