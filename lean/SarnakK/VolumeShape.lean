module

public import SarnakK.KaiVolume

/-!
# From a positive lattice density to volume normalization
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses
open Filter Topology

def classScale (R : ℝ) : ℕ := 3 * ⌊R⌋₊

theorem classScale_tendsto : Tendsto classScale atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_nat_floor_atTop
  exact fun R => Nat.le_mul_of_pos_left ⌊R⌋₊ (by decide : 0 < 3)

theorem volume_shape {D V : ℝ → ℝ} {k : ℕ} {a : ℝ} (ha : 0 < a)
    (hd : Tendsto (fun R => D R / (⌊R⌋₊ : ℝ) ^ k) atTop (𝓝 a))
    (hv : ∀ᶠ R in atTop, V R = a * (⌊R⌋₊ : ℝ) ^ k) :
    Tendsto (fun R => V R / D R) atTop (𝓝 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, (classScale R : ℝ) ^ k ≤ C * D R := by
  have hp : ∀ᶠ R : ℝ in atTop, 0 < (⌊R⌋₊ : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).eventually
      (eventually_gt_atTop 0)
  constructor
  · have h := (tendsto_const_nhds (x := a)).div hd ha.ne'
    rw [div_self ha.ne'] at h
    refine h.congr' ?_
    filter_upwards [hv] with R hR
    rw [hR,Pi.div_apply,div_div_eq_mul_div]
  · refine ⟨(3:ℝ)^k / (a / 2),by positivity,?_⟩
    filter_upwards [hp,(tendsto_order.mp hd).1 _ (half_lt_self ha)] with R hR hg
    have hl := ((lt_div_iff₀ (pow_pos hR k)).mp hg).le
    rw [classScale,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    calc
      _ = (3:ℝ)^k / (a/2) * (a/2 * (⌊R⌋₊ : ℝ)^k) := by
        rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end SarnakK.PrimeClasses
