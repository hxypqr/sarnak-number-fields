module

public import SarnakK.HeckeDecay
public import SarnakK.HeckeLocalZeros

/-!
# The regular part of a smoothed prime integral

The input on zeros is a bound at real part two and a remainder
estimate for the local partial fractions. We use four powers of
decay for the Mellin weight. The resulting estimate is uniform in
the vertical parameter and retains the logarithm of the conductor.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def scaleWeight (X : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ := (X : ℂ) ^ z * w z

theorem scaleWeight_differentiable {X : ℝ} (hx : 0 < X)
    {w : ℂ → ℂ} (hw : Differentiable ℂ w) : Differentiable ℂ (scaleWeight X w) :=
  (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul hw

abbrev sigma₀ : ℝ := 7 / 8 + 1 / 100

def logWeight (B T y : ℝ) := 1 + Real.log (B * (T + |y|)) ^ 2

def LocalFractions (D : Regularized χ) (B T C : ℝ) : Prop :=
  ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ∃ Z : Multiset ℂ,
    (∀ ρ ∈ Z, D.F ρ = 0 ∧ 0 ≤ ρ.re ∧ |z.im - ρ.im| ≤ 1) ∧
    (Z.map (atTwo z.im)).sum ≤ C * logWeight B T z.im ∧
    ‖logDeriv D.F z - (Z.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ C * logWeight B T z.im

theorem Regularized.weighted_log (D : Regularized χ)
    {B T C : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hf : LocalFractions D B T C) {z : ℂ} (hz : z.re ∈ Icc sigma₀ 2) :
    ‖logDeriv D.F z‖ ≤ 501 * C * (3 + 2 * Real.log (B * T) ^ 2) * (1 + z.im ^ 2) := by
  obtain ⟨Z,hZ,h₂,hr⟩ := hf z hz
  refine (D.from_partial_fractions hz.1 Z hZ h₂ hr).trans ?_
  calc
    _ = 501 * C * logWeight B T z.im := by ring
    _ ≤ 501 * C * ((3 + 2 * Real.log (B * T) ^ 2) * (1 + z.im ^ 2)) :=
      mul_le_mul_of_nonneg_left (conductor_weight hB hT z.im) (by positivity)
    _ = _ := by ring

theorem Regularized.shift_bound (D : Regularized χ)
    {B T C W X : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hW : 0 ≤ W) (hX : 1 ≤ X) (hf : LocalFractions D B T C)
    {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hw' : ∀ z : ℂ, z.re ∈ Icc sigma₀ 2 → ‖w z‖ * (1 + z.im ^ 2) ^ 2 ≤ W) :
    let g := D.integrand (scaleWeight X w)
    Integrable (vertical g sigma₀) ∧ Integrable (vertical g 2) ∧
      (∫ y, vertical g 2 y) = (∫ y, vertical g sigma₀ y) ∧
      ‖∫ y, vertical g 2 y‖ ≤
        W * (501 * C * (3 + 2 * Real.log (B * T) ^ 2)) * X ^ sigma₀ * Real.pi := by
  have hx : 0 < X := by linarith
  have hd := scaleWeight_differentiable hx hw
  refine shift_with_decay (g := D.integrand (scaleWeight X w))
    (a := sigma₀) (b := 2) (by norm_num [sigma₀]) (by norm_num [sigma₀])
    (A := W * (501 * C * (3 + 2 * Real.log (B * T) ^ 2))) (by positivity) hX
    (fun z hz => (hd z).mul (D.analytic_log z hz).differentiableAt.neg) ?_
  intro z hz
  rw [Regularized.integrand, scaleWeight, norm_mul, norm_mul, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < 1 + z.im ^ 2)]
  let A := 501 * C * (3 + 2 * Real.log (B * T) ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  have h := D.weighted_log hB hT hC hf hz
  calc
    _ ≤ X ^ z.re * ‖w z‖ * (A * (1 + z.im ^ 2)) * (1 + z.im ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = ‖w z‖ * (1 + z.im ^ 2) ^ 2 * A * X ^ z.re := by ring
    _ ≤ W * A * X ^ z.re :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw' z hz) hA) (by positivity)

end SarnakK.Hecke
