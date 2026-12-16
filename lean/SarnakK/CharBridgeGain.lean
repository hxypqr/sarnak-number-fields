module

public import SarnakK.CharBridgeSmoothed

/-! # Numerical form of the low spectrum and the mean square gain -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem exceptional_bound {p E W G n : ℝ} {d : ℕ}
    (hp : 0 < p) (hW : 1 ≤ W) (hG : 0 ≤ G)
    (hn : n ≤ G * ((8/p)⁻¹)^d)
    (he : p^(d+2)*E^2 ≤ 1) :
    n*(5/4*E)^2 ≤ (p⁻¹)^2 * (G * (5/4)^2) * W^2 := by
  have hn' : n ≤ G*p^d := by
    refine hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hG)
    rw [inv_div]
    linarith
  calc
    _ ≤ G*p^d*(5/4*E)^2 := mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
    _ = (p⁻¹)^2 * (G * (5/4)^2) * (p^(d+2)*E^2) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans (one_le_pow₀ hW)) (by positivity)

set_option maxHeartbeats 1200000 in
theorem gain_bound {p E W G n Y r T M L C F : ℝ} {d : ℕ}
    (hp : 0 < p) (hW : 1 ≤ W) (hG : 0 ≤ G) (hY : 0 < Y) (hT : 0 < T)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hn : n ≤ G*((8/p)⁻¹)^d)
    (he : p^(d+2)*E^2 ≤ 1) (hr : r⁻¹ = T*Y)
    (hf : F ≤ L*W^2*Y^d) :
    C * Real.sqrt ((p⁻¹)^2 * ((F/(Y^d)^2) * (M*(r⁻¹)^d)) + n * (5/4*E)^2) ≤
      Real.sqrt (L*M*T^d + G*(5/4)^2)*C^2*p⁻¹*W := by
  have hP := exceptional_bound hp hW hG hn he
  have h₁ : (F/(Y^d)^2)*(M*(r⁻¹)^d) ≤ L*M*T^d*W^2 := by
    rw [hr,mul_pow]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (sq_nonneg _))
      (by positivity : 0 ≤ M*(T^d*Y^d))).trans_eq ?_
    field_simp
  have h₂ : (p⁻¹)^2*((F/(Y^d)^2)*(M*(r⁻¹)^d)) + n*(5/4*E)^2 ≤
      (Real.sqrt (L*M*T^d + G*(5/4)^2)*p⁻¹*W)^2 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) hP).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have h₃ := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_sq (by positivity)] at h₃
  exact (mul_le_mul (le_self_pow₀ hC (by decide : 2 ≠ 0)) h₃
    (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem combine_gain {x y z A B C p D W U : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hD : 0 ≤ D) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (h : x ≤ y + z) (hy : y ≤ A*C^2*p*W) (hz : z ≤ B*C^2*(D*p+U)*W) :
    x ≤ (A+B)*C^2*(p+D*p+U)*W := by
  have h₁ : 0 ≤ B*C^2*p*W := by positivity
  have h₂ : 0 ≤ A*C^2*(D*p+U)*W := by positivity
  linarith only [h,hy,hz,h₁,h₂]

end SarnakK.PrimeTransfer
