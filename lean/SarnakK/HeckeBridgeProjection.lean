module

public import SarnakK.HeckeBridgeCircleShift

/-!
# Uniform bounds on central projections and their oscillation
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

variable {f g : 𝕋 → ℝ} {b : ℝ}

theorem coeff_norm (k : ℤ) (h : ∀ z, |f z| ≤ b) : ‖coeff f k‖ ≤ b := by
  simp only [coeff,fourierCoeff,smul_eq_mul]
  refine (norm_integral_le_of_norm_le_const (C := b) ?_).trans_eq
    (by rw [probReal_univ,mul_one])
  filter_upwards with z
  simpa only [norm_mul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs]
    using h z

theorem coeff_sub (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    coeff f k - coeff g k = coeff (fun z => f z - g z) k := by
  have hi {a : 𝕋 → ℝ} (h : Continuous a) :
      Integrable (fun z => fourier (-k) z * (a z:ℂ)) μ :=
    integrable_circle ((fourier (-k)).continuous.mul (Complex.continuous_ofReal.comp h))
  simp only [coeff,fourierCoeff,smul_eq_mul,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (hi hf) (hi hg)]

namespace CircleShift

variable {X : Type} (s : CircleShift X) {F G : X → ℝ} {x y : X}

theorem project_norm (k : ℤ) (h : ∀ a, |F a| ≤ b) (x : X) :
    ‖s.project k F x‖ ≤ b :=
  coeff_norm k (fun z => h (s.act z x))

theorem project_variation (k : ℤ)
    (hf : Continuous (fun z => F (s.act z x))) (hg : Continuous (fun z => G (s.act z y)))
    (h : ∀ z, |F (s.act z x) - G (s.act z y)| ≤ b) :
    ‖s.project k F x - s.project k G y‖ ≤ b := by
  rw [project,project,coeff_sub hf hg]
  exact coeff_norm k h

theorem average_norm (h : ∀ a, |F a| ≤ b) (x : X) :
    |s.average F x| ≤ b := by
  simpa only [project,coeff_zero,Complex.norm_real,Real.norm_eq_abs,average]
    using s.project_norm 0 h x

theorem average_variation
    (hf : Continuous (fun z => F (s.act z x))) (hg : Continuous (fun z => G (s.act z y)))
    (h : ∀ z, |F (s.act z x) - G (s.act z y)| ≤ b) :
    |s.average F x - s.average G y| ≤ b := by
  simpa only [project,coeff_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,average]
    using s.project_variation 0 hf hg h

end CircleShift
end SarnakK.Vertical
