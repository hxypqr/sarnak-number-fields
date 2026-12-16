module

public import SarnakK.PrimeExpansion

/-!
# Fourier expansion with an angular modulation

The modulation shifts every angular mode. The compensator absorbs
its restriction to integral units together with the residue character.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K

def shiftedWeight (σ : ↥(normOne K) →ₜ* Circle) (η : MulChar (labelRing K b) ℂ)
    (W : C(V, ℂ)) (Q : ℝ) (p : PrimeElement K) : ℂ :=
  (σ (direction (arch K p.val)) : ℂ) * primeWeight η W Q p

private theorem shifted_period_sum (σ : ↥(normOne K) →ₜ* Circle)
     {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F) (x : ↥(normOne K)) :
    HasSum (fun e : (𝓞 K)ˣ => η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) * F (x * normUnits K e))
      ((τ x : ℂ) * twistedPeriod τ F hF (QuotientGroup.mk x)) := by
  have hs := periodize_hasSum (CompactFourier.wave τ⁻¹ * F)
    (hF.mul_left (f := fun y => CompactFourier.wave τ⁻¹ y)) x
  refine (hs.mul_left (τ x : ℂ)).congr_fun fun e => ?_
  symm
  have hu : (τ (normUnits K e) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have he : η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) =
      (τ (normUnits K e) : ℂ)⁻¹ := by
    apply mul_right_cancel₀ hu
    rw [inv_mul_cancel₀ hu, mul_assoc]
    exact hτ e
  change (τ x : ℂ) * ((((τ (x * normUnits K e))⁻¹ : Circle) : ℂ) * F (x * normUnits K e)) = _
  rw [he,map_mul τ,Circle.coe_inv,Circle.coe_mul,mul_inv_rev]
  have hx : (τ x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← mul_assoc,mul_left_comm (τ x : ℂ),mul_inv_cancel₀ hx,mul_one]

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem shifted_expansion (σ : ↥(normOne K) →ₜ* Circle)
     {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ r : ℝ, 0 < r → Summable (fun ν => radialCoeff μ τ W hW ν r))
    (p : PrimeElement K) :
    HasSum (fun ν => rayMode η (angularFamily (σ * τ) ν) (radialCoeff μ τ W hW ν)
      (Q ^ Module.finrank ℚ K) p) (∑' e : (𝓞 K)ˣ, shiftedWeight σ η W Q (unitTranslate p e)) := by
  let r := (Ideal.absNorm (primePlace p).asIdeal : ℝ) / Q ^ Module.finrank ℚ K
  have hp : 0 < (Ideal.absNorm (primePlace p).asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.property.ne_zero))
  have hr : 0 < r := div_pos hp (pow_pos hQ _)
  have hs := h r hr
  simp only [radialCoeff, dite_eq_left hr] at hs
  let x := direction (arch K p.val)
  have hi := CompactFourier.inversion μ (ang_separate K)
    (twistedPeriod τ (radialSlice W r) (radialSlice_compact W hW hr)) hs (QuotientGroup.mk x)
  let a := (σ x : ℂ) * (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * η (reduceLabel K b p.val)
  have he (e : (𝓞 K)ˣ) :
      shiftedWeight σ η W Q (unitTranslate p e) =
        a * (η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) *
          radialSlice W r (x * normUnits K e)) := by
    unfold a x r
    rw [shiftedWeight,direction_translate,map_mul σ,Circle.coe_mul,primeWeight,unit_place,prime_radial W hQ]
    rw [show (unitTranslate p e).val = p.val * (e : 𝓞 K) from rfl,map_mul (reduceLabel K b),map_mul η]
    ring
  simp_rw [he]
  rw [tsum_mul_left, (shifted_period_sum σ hτ _ (radialSlice_compact W hW hr) x).tsum_eq]
  refine ((hi.mul_left (τ x : ℂ)).mul_left a).congr_fun fun ν => ?_
  symm
  change a * ((τ x : ℂ) * (_ * _)) = (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
    (η (reduceLabel K b p.val) * ((σ x : ℂ) * (τ x : ℂ) * (ν (QuotientGroup.mk x) : ℂ))) *
      radialCoeff μ τ W hW ν r
  rw [radialCoeff,dite_eq_left hr]
  unfold a
  ring

end SarnakK.Hecke
