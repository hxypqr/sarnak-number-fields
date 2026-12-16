module

public import SarnakK.AngularFourier
public import SarnakK.RayEstimate
public import SarnakK.RadialSlice
public import SarnakK.PrimeSupport

/-!
# A radial Fourier expansion for a sum over prime generators

The weight is evaluated on the scaled mixed embedding of the element.
The expansion is proved on each orbit of associates, with the residue
twist retained. The only convergence input on that orbit is absolute
summability of the Fourier coefficients at its normalized norm.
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

def primeWeight (η : MulChar (labelRing K b) ℂ) (W : C(V, ℂ)) (Q : ℝ)
    (p : PrimeElement K) : ℂ :=
  (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
    η (reduceLabel K b p.val) * W (Q⁻¹ • arch K p.val)

theorem primeWeight_summable (η : MulChar (labelRing K b) ℂ) (W : C(V, ℂ))
    (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q) : Summable (primeWeight η W Q) := by
  exact prime_summable W hW hQ _ (fun p hp => by rw [primeWeight,hp,mul_zero])

theorem direction_translate (p : PrimeElement K) (e : (𝓞 K)ˣ) :
    direction (arch K (unitTranslate p e).val) = direction (arch K p.val) * normUnits K e := by
  have hp : mixedEmbedding.norm (arch K p.val) ≠ 0 := by
    rw [norm_arch]
    exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp p.property.ne_zero)
  have he : mixedEmbedding.norm (normUnits K e).val.val = 1 := (normUnits K e).property
  change direction (arch K (p.val * (e : 𝓞 K))) = _
  rw [map_mul (arch K),← normUnits_val K e,direction_mul hp (ne_of_eq_of_ne he one_ne_zero),
    direction_normOne]

theorem prime_radial (W : C(V, ℂ)) {Q : ℝ} (hQ : 0 < Q) (p : PrimeElement K)
    (e : (𝓞 K)ˣ) :
    radialSlice W ((Ideal.absNorm (primePlace p).asIdeal : ℝ) / Q ^ Module.finrank ℚ K)
      (direction (arch K p.val) * normUnits K e) =
      W (Q⁻¹ • arch K (unitTranslate p e).val) := by
  have h := radialSlice_ideal W hQ _ (generator_nonzero (unitTranslate p e))
  change radialSlice W ((Ideal.absNorm (primePlace (unitTranslate p e)).asIdeal : ℝ) /
    Q ^ Module.finrank ℚ K) (direction (arch K (unitTranslate p e).val)) = _ at h
  rw [unit_place,direction_translate] at h
  exact h

variable [MeasurableSpace (AngQuot K)] (μ : Measure (AngQuot K))

def radialCoeff (τ : ↥(normOne K) →ₜ* Circle) (W : C(V, ℂ))
    (hW : HasCompactSupport W) (ν : AngMode K) (r : ℝ) : ℂ :=
  if hr : 0 < r then
    CompactFourier.coeff μ (twistedPeriod τ (radialSlice W r) (radialSlice_compact W hW hr)) ν
  else 0

variable [BorelSpace (AngQuot K)] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem prime_expansion {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ r : ℝ, 0 < r → Summable (fun ν => radialCoeff μ τ W hW ν r))
    (p : PrimeElement K) :
    HasSum (fun ν => rayMode η (angularFamily τ ν) (radialCoeff μ τ W hW ν)
      (Q ^ Module.finrank ℚ K) p) (∑' e : (𝓞 K)ˣ, primeWeight η W Q (unitTranslate p e)) := by
  let r := (Ideal.absNorm (primePlace p).asIdeal : ℝ) / Q ^ Module.finrank ℚ K
  have hp : 0 < (Ideal.absNorm (primePlace p).asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.property.ne_zero))
  have hr : 0 < r := div_pos hp (pow_pos hQ _)
  have hs := h r hr
  simp only [radialCoeff, dite_eq_left hr] at hs
  have hi := angular_inversion μ hτ _ (radialSlice_compact W hW hr) hs
    (direction (arch K p.val))
  let a := (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * η (reduceLabel K b p.val)
  have he (e : (𝓞 K)ˣ) :
      primeWeight η W Q (unitTranslate p e) =
        a * (η (reduceLabel K b e.val) *
          radialSlice W r (direction (arch K p.val) * normUnits K e)) := by
    unfold a r
    rw [primeWeight,unit_place,prime_radial W hQ]
    rw [show (unitTranslate p e).val = p.val * (e : 𝓞 K) from rfl,map_mul (reduceLabel K b),map_mul η]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  refine (hi.mul_left a).congr_fun fun ν => ?_
  symm
  change a * (_ * _) = (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
    (η (reduceLabel K b p.val) * (unitModeChar τ ν (direction (arch K p.val)) : ℂ)) *
      radialCoeff μ τ W hW ν r
  rw [radialCoeff,dite_eq_left hr]
  unfold a
  ring

end SarnakK.Hecke
