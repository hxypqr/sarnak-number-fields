module

public import SarnakK.CharBridgeZetaNumerator
public import SarnakK.CharBridgeNonNorm

/-! # The required substrip of the Dedekind zeta convexity bound -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


/-- External input. H. Rademacher, On the Phragmén–Lindelöf theorem and
some applications, Math. Z. 72 (1959), Theorem 4. See also Kadiri and Ng,
Explicit zero density theorems for Dedekind zeta functions, JNT 132 (2012),
the display immediately preceding (17). We specialize to η = 1/4,
restrict the strip on the left, and multiply both sides by |s-1|.
The value at the pole is excluded. -/
def RademacherBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, ZetaNumerator K Z → ∀ z : ℂ, z.re ∈ Icc (7/8) (5/4) → z ≠ 1 →
    ‖Z z‖ ≤ 3 * ‖z+1‖ *
      (((NumberField.discr K).natAbs : ℝ) *
        (‖z+1‖ / (2*Real.pi))^(Module.finrank ℚ K)) ^ ((5/4-z.re)/2) *
      ‖riemannZeta (5/4)‖^(Module.finrank ℚ K)

theorem RademacherBound.polynomial (h : RademacherBound K)
    {Z : ℂ → ℂ} (hZ : ZetaNumerator K Z)
    {z : ℂ} (hz : z.re ∈ Icc (7/8) (5/4)) (hne : z ≠ 1)
    {U : ℝ} (hu : 1 ≤ U) (hu' : ‖z+1‖ ≤ U) :
    ‖Z z‖ ≤ (3 * discrBase K * ‖riemannZeta (5/4)‖^dK) * (U^dK)^2 := by
  have hup := zero_lt_one.trans_le hu
  have hD : 1 ≤ discrBase K := one_le_discrBase
  have hd : 1 ≤ dK := Module.finrank_pos
  have hU : 1 ≤ U^dK := one_le_pow₀ hu
  have h₀ : ‖z+1‖ ≤ U^dK :=
    hu'.trans (by simpa using pow_le_pow_right₀ hu hd)
  have ha : ‖z+1‖ / (2*Real.pi) ≤ U :=
    (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hu'
  have he : 0 ≤ (5/4-z.re)/2 := by linarith [hz.2]
  have he' : (5/4-z.re)/2 ≤ 1 := by linarith [hz.1]
  have h₁ : (((NumberField.discr K).natAbs : ℝ) * (‖z+1‖/(2*Real.pi))^dK) ^
      ((5/4-z.re)/2) ≤ discrBase K * U^dK := by
    have hx := one_le_mul_of_one_le_of_one_le hD hU
    exact (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) ha _)
        (by positivity) discrBase_pos.le) he).trans
      ((Real.rpow_le_rpow_of_exponent_le hx he').trans_eq (Real.rpow_one _))
  refine (h _ hZ z hz hne).trans ?_
  calc
    _ ≤ 3 * U^dK * (discrBase K * U^dK) * ‖riemannZeta (5/4)‖^dK :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

end SarnakK.Hecke