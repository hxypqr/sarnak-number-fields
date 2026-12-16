module

public import SarnakK.CompactFourier
public import SarnakK.Periodized
public import SarnakK.AngSeparate
public import SarnakK.AngularLift

/-!
# Fourier expansion with a prescribed character on integral units

Divide the weight by a fixed extension of the inverse residue character.
Its periodization is a continuous function on the compact quotient.
Multiplication by the extension after inversion restores the unit twist.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory SarnakK.ColourMatrix SarnakK.Frequency

variable {K : Type} [Field K] [NumberField K] {b : ℕ}

abbrev AngMode (K : Type) [Field K] [NumberField K] := AngQuot K →ₜ* Circle

def unitModeChar (τ : ↥(normOne K) →ₜ* Circle) (ν : AngMode K) :
    ↥(normOne K) →ₜ* Circle :=
  τ * ν.comp ⟨QuotientGroup.mk' (normUnits K).range, QuotientGroup.continuous_mk⟩

theorem unitModeChar_unit (τ : ↥(normOne K) →ₜ* Circle) (ν : AngMode K) (e : (𝓞 K)ˣ) :
    unitModeChar τ ν (normUnits K e) = τ (normUnits K e) := by
  have he : QuotientGroup.mk' (normUnits K).range (normUnits K e) = 1 :=
    (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr ⟨e,rfl⟩
  change τ (normUnits K e) * ν (QuotientGroup.mk' (normUnits K).range (normUnits K e)) = _
  rw [he,map_one,mul_one]

def angularFamily (τ : ↥(normOne K) →ₜ* Circle) (ν : AngMode K) :
    mixedEmbedding.mixedSpace K → ℂ := angularLift (unitModeChar τ ν)

theorem angularFamily_compatible {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1)
    (ν : AngMode K) (e : (𝓞 K)ˣ) :
    η (reduceLabel K b e.val) * angularFamily τ ν (arch K e.val) = 1 := by
  rw [angularFamily,angularLift_unit,unitModeChar_unit,hτ]

def twistedPeriod (τ : ↥(normOne K) →ₜ* Circle) (F : C(↥(normOne K), ℂ))
    (hF : HasCompactSupport F) : C(AngQuot K, ℂ) :=
  periodize (CompactFourier.wave τ⁻¹ * F)
    (hF.mul_left (f := fun x => CompactFourier.wave τ⁻¹ x))

theorem twistedPeriod_sum {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1)
    (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F) (x : ↥(normOne K)) :
    HasSum (fun e : (𝓞 K)ˣ => η (reduceLabel K b e.val) * F (x * normUnits K e))
      ((τ x : ℂ) * twistedPeriod τ F hF (QuotientGroup.mk x)) := by
  have hs := periodize_hasSum (CompactFourier.wave τ⁻¹ * F)
    (hF.mul_left (f := fun y => CompactFourier.wave τ⁻¹ y)) x
  refine (hs.mul_left (τ x : ℂ)).congr_fun fun e => ?_
  symm
  have hu : (τ (normUnits K e) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have he : η (reduceLabel K b e.val) = (τ (normUnits K e) : ℂ)⁻¹ :=
    mul_right_cancel₀ hu ((hτ e).trans (inv_mul_cancel₀ hu).symm)
  change (τ x : ℂ) * ((((τ (x * normUnits K e))⁻¹ : Circle) : ℂ) * F (x * normUnits K e)) = _
  rw [he,map_mul τ,Circle.coe_inv,Circle.coe_mul,mul_inv_rev]
  have hx : (τ x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← mul_assoc,mul_left_comm (τ x : ℂ),mul_inv_cancel₀ hx,mul_one]

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem angular_inversion {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1)
    (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F)
    (h : Summable (CompactFourier.coeff μ (twistedPeriod τ F hF))) (x : ↥(normOne K)) :
    HasSum (fun ν : AngMode K =>
        CompactFourier.coeff μ (twistedPeriod τ F hF) ν * (unitModeChar τ ν x : ℂ))
      (∑' e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * F (x * normUnits K e)) := by
  have hs := CompactFourier.inversion μ (ang_separate K) (twistedPeriod τ F hF) h
    (QuotientGroup.mk x)
  rw [(twistedPeriod_sum hτ F hF x).tsum_eq]
  refine (hs.mul_left (τ x : ℂ)).congr_fun fun ν => ?_
  have he : (unitModeChar τ ν x : ℂ) = (τ x : ℂ) * (ν (QuotientGroup.mk x) : ℂ) := rfl
  rw [he]
  ring

end SarnakK.Hecke
