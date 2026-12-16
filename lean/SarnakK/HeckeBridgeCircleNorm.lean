module

public import SarnakK.HeckeBridgeCircleShift

/-!
# Bounding the distance on the central circle by a single character
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Vertical
open MeasureTheory AddCircle
open scoped Classical BigOperators ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

open Real

theorem circle_representative (z : 𝕋) : ∃ x : ℝ, (x:𝕋) = z ∧ |x| = ‖z‖ ∧ |x| ≤ 1/2 := by
  let x := equivIco (1:ℝ) (-1/2) z
  have he : (x.val : 𝕋) = z := coe_equivIco
  have hb : |x.val| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [x.property.1,x.property.2]
  exact ⟨x.val,he,by rw [← he,norm_coe_eq_abs_iff _ one_ne_zero |>.mpr
    (by rwa [abs_one])],hb⟩

theorem circle_norm_le (z : 𝕋) : ‖z‖ ≤ ‖fourier 1 z - 1‖ := by
  obtain ⟨x,rfl,he,hx⟩ := circle_representative z
  rw [← he,fourier_coe_apply,show
    2 * (π:ℂ) * Complex.I * ((1:ℤ):ℂ) * x / ((1:ℝ):ℂ) =
      Complex.I * ((2*π*x:ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_two,
    show 2*π*x/2 = π*x by ring]
  have h : |π*x| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have hh := mul_abs_le_abs_sin h
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hh
  linarith only [hh,abs_nonneg x]

end SarnakK.Vertical
