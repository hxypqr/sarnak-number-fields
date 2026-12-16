module

public import SarnakK.CharBridgeRadial

/-! # Archimedean modulation on the lattice and on a scaled test function -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def archPhase (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (x : 𝓞 K) : ℂ :=
  if x = 0 then 0 else (σ (direction (arch K x)) : ℂ) *
    normOsc t (Ideal.absNorm (Ideal.span {x}) : ℝ)

@[simp] theorem archPhase_zero (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) : archPhase σ t 0 = 0 := by
  simp [archPhase]

theorem archPhase_unit (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) {x : 𝓞 K} (hx : x ≠ 0) :
    ‖archPhase σ t x‖ = 1 := by
  have hp : 0 < (Ideal.absNorm (Ideal.span {x}) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hx)))
  rw [archPhase,ite_eq_right hx,norm_mul,normOsc_unit t hp]
  simp

theorem archPhase_mul (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (x y : 𝓞 K) :
    archPhase σ t (x*y) = archPhase σ t x * archPhase σ t y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simp only [archPhase,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),
    map_mul (arch K),direction_mul (arch_norm_ne hx) (arch_norm_ne hy),map_mul σ,
    Circle.coe_mul,← Ideal.span_singleton_mul_span_singleton,map_mul Ideal.absNorm,
    normOsc,Complex.ofReal_natCast,Nat.cast_mul,Complex.ofReal_mul,Complex.natCast_mul_natCast_cpow]
  ring

def phaseWeight (F : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ))
    (Y : ℝ) (x : 𝓞 K) :=
  (weight .liouville x : ℂ) * F x * archPhase σ t x * W (Y⁻¹ • arch K x)

theorem phaseWeight_scale (F : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) {Y : ℝ} (hY : 0 < Y) (x : 𝓞 K) :
    phaseWeight F σ t W Y x = normOsc t (Y^dK) * elementWeight F σ t W Y x := by
  by_cases hx : x = 0
  · simp [hx,phaseWeight,elementWeight]
  have hn : normOsc t (Y^dK) ≠ 0 := norm_pos_iff.mp (by
    rw [normOsc_unit t (pow_pos hY _)]; norm_num)
  have he : normOsc t ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Y^dK) =
      normOsc t (Ideal.absNorm (Ideal.span {x}) : ℝ) / normOsc t (Y^dK) := by
    rw [normOsc,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hY.le _)]
    rfl
  rw [phaseWeight,archPhase,ite_eq_right hx,elementWeight,he]
  field_simp

theorem phaseWeight_norm_sum (F : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) {Y : ℝ} (hY : 0 < Y) :
    ‖∑' x, phaseWeight F σ t W Y x‖ = ‖∑' x, elementWeight F σ t W Y x‖ := by
  simp_rw [phaseWeight_scale F σ t W hY]
  rw [tsum_mul_left,norm_mul,normOsc_unit t (pow_pos hY _),one_mul]

end SarnakK.Hecke
