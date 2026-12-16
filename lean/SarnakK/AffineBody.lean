module

public import SarnakK.CubeBody

/-!
# Geometric facts for a fixed CRT class

Write q for the modulus and b for any fixed lift. The normalized
coordinates of b + q z must lie in the unit body. Translation
preserves its volume and both scalar changes act in the full
parameter dimension, including the origin.
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiForms
open MeasureTheory
open scoped Classical

variable {d m : ℕ}
local notation "E" => (Axis d m → ℝ)

def affineBody (b : E) (q r : ℝ) : Set E :=
  (q • ·) ⁻¹' ((b + ·) ⁻¹' ((r⁻¹ • ·) ⁻¹' cubeBody d m))

theorem affineBody_convex (b : E) (q r : ℝ) : Convex ℝ (affineBody b q r) := by
  intro x hx y hy a c ha hc hac
  have h := cubeBody_convex d m
    (show r⁻¹ • (b + q • x) ∈ cubeBody d m from hx)
    (show r⁻¹ • (b + q • y) ∈ cubeBody d m from hy) ha hc hac
  change r⁻¹ • (b + q • (a • x + c • y)) ∈ cubeBody d m
  convert h using 1
  ext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [show c = 1 - a by linarith]
  ring

theorem affineBody_closed (b : E) (q r : ℝ) : IsClosed (affineBody b q r) :=
  (cubeBody_closed d m).preimage
    (show Continuous (fun x : E => r⁻¹ • (b + q • x)) by fun_prop)

theorem affineBody_coord {b x : E} {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (hb : ∀ i, |b i| ≤ r) (hx : x ∈ affineBody b q r) (i : Axis d m) :
    |x i| ≤ 3 * r := by
  have h := cubeBody_coord (show r⁻¹ • (b + q • x) ∈ cubeBody d m from hx) i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Real.norm_eq_abs] at h
  rw [← div_eq_inv_mul,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h
  have hu := abs_sub (b i + q * x i) (b i)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (zero_lt_one.trans_le hq)] at hu
  linarith [hb i, mul_le_mul_of_nonneg_right hq (abs_nonneg (x i))]

theorem axis_rank (d m : ℕ) : Module.finrank ℝ (Axis d m → ℝ) = d * (m+1) := by
  simp [Axis,Module.finrank_pi]

theorem affineBody_volume (b : E) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    volume.real (affineBody b q r) =
      volume.real (cubeBody d m) / q ^ (d * (m+1)) * r ^ (d * (m+1)) := by
  rw [measureReal_def,affineBody,Measure.addHaar_preimage_smul volume hq.ne',
    measure_preimage_add,Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),
    axis_rank, inv_pow,inv_inv,abs_of_pos (by positivity : 0 < (q ^ (d * (m+1)))⁻¹),
    abs_of_pos (pow_pos hr _),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    measureReal_def]
  ring

end SarnakK.KaiForms
