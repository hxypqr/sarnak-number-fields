module

public import SarnakK.CharBridgeDilation
public import SarnakK.CharBridgePhase

/-! # The Fourier expansion with a fixed divisor removed -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def elemNorm (a : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {a})

theorem elemNorm_pos {a : 𝓞 K} (ha : a ≠ 0) : 0 < elemNorm a :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)))

theorem elemNorm_mul (a x : 𝓞 K) : elemNorm (a*x) = elemNorm a * elemNorm x := by
  rw [elemNorm,← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul]
  rfl

@[simp] theorem elemNorm_one : elemNorm (1 : 𝓞 K) = 1 := by
  simp [elemNorm]

theorem phaseWeight_mul_sum (F : 𝓞 K → ℂ) (σ : ↥(normOne K) →ₜ* Circle)
    (t : ℝ) (W : C(V, ℂ)) {Y : ℝ} (hY : 0 < Y) (a : 𝓞 K) :
    ‖∑' x, phaseWeight F σ t W Y (a*x)‖ = ‖∑' x, elementWeight F σ t W Y (a*x)‖ := by
  simp_rw [phaseWeight_scale F σ t W hY]
  rw [tsum_mul_left,norm_mul,normOsc_unit t (pow_pos hY _),one_mul]

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem EigenResidue.pull_expansion {η : MulChar (labelRing K b) ℂ}
    {F : 𝓞 K → ℂ} (hF : EigenResidue η F)
    {σ τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (t : ℝ) (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    {r R : ℝ} (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (h : ∀ x : ℝ, 0 < x → Summable (fun ν => radialCoeff μ τ W hW ν x))
    {χ : AngMode K → HeckeCharacter K}
    (hRay : ∀ ν, EigenRay (Ideal.span {(b : 𝓞 K)}) (χ ν)
      (fun x => F x * angularFamily (σ * τ) ν (arch K x))) {a : 𝓞 K} (ha : a ≠ 0) :
    HasSum (fun ν => ∑' J, idealSignal
      (pullWeight a (fun x => F x * angularFamily (σ * τ) ν (arch K x)))
      (twistNorm t (radialCoeff μ τ W hW ν)) (Q ^ dK / elemNorm a) J)
      (∑' x, elementWeight F σ t W Q (a*x)) := by
  have hi : Function.Injective (fun x => a*x) := fun _ _ h => mul_left_cancel₀ ha h
  have hg := (elementWeight_summable F σ t W hW hQ).comp_injective hi
  refine signal_modes _ _ (div_pos (pow_pos hQ dK) (elemNorm_pos ha))
    (fun i x hx => (twistNorm_support (radialCoeff_support μ τ W hW hs i) t x hx).2)
    (fun x => elementWeight F σ t W Q (a*x)) hg ?_
  intro J
  rw [elementSum_mul ha]
  exact (hF.element_expansion μ hτ t W hW hQ h _).congr_fun
    (fun ν => ((hRay ν).signal_mul ha _ _ J).symm)

end SarnakK.Hecke
