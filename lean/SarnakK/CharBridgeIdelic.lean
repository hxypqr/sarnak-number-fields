module

public import SarnakK.LocalExtension
public import SarnakK.PoleClassification

/-!
# The norm branch of idèlic continuation

The local modulus calculation follows the normalization in
Rogerhu12/hecke-seven-eighths (Apache-2.0), commit
c77efa9237c4635ed61933fbca98722c359c984a, files
`src/HeckeGeneral/Characters/LocalComponent.lean` and `LocalUniformizer.lean`.
We work directly with the class character and the coefficients of this project.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical NNReal

variable {K : Type} [Field K] [NumberField K]

/-- Pullback of the usual negative-logarithm norm twist to the idèle group. -/
def IdelicPower (χ : HeckeCharacter K) (t : ℝ) : Prop :=
  ∀ x : IdeleGroup (𝓞 K) K,
    χ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) x) =
      Circle.exp (t * (-Real.log (‖x.val.1‖ * ‖x.val.2‖)))

variable {χ : HeckeCharacter K} {t : ℝ}

theorem IdelicPower.local_value (ht : IdelicPower χ t)
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) =
      Circle.exp (t * (-Real.log ‖u.val‖)) := by
  refine (ht (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)).trans ?_
  let a := IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion K v
  have ho : ‖(1 : InfiniteAdeleRing K)‖ = 1 := by
    rw [InfiniteAdeleRing.norm_def]
    change (∏ w : InfinitePlace K, ‖(1 : w.Completion)‖ ^ w.mult) = 1
    simp
  have hf : ‖a u.val‖ = ‖u.val‖ := by
    refine (NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit (Units.map a u)).trans ?_
    change (∏ᶠ w, ‖a u.val w‖) = _
    rw [finprod_eq_single _ v]
    · rw [show a u.val v = u.val from Pi.mulSingle_eq_same v u.val]
    · intro w hw
      rw [show a u.val w = 1 from Pi.mulSingle_eq_of_ne hw u.val, norm_one]
  change Circle.exp (t * (-Real.log (‖(1 : InfiniteAdeleRing K)‖ * ‖a u.val‖))) = _
  rw [ho, one_mul, hf]

theorem IdelicPower.unramified (ht : IdelicPower χ t)
    (v : HeightOneSpectrum (𝓞 K)) : IsUnramifiedAt χ v := by
  intro u hu
  have he : ‖u.val‖ = 1 := (Valued.toNormedField.norm_eq_one_iff
    (L := v.adicCompletion K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu)
  rw [ht.local_value, he]
  simp

theorem IdelicPower.prime (ht : IdelicPower χ t)
    (v : HeightOneSpectrum (𝓞 K)) :
    primeValue χ v = (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I) := by
  obtain ⟨u, hu⟩ := local_uniformizer v
  have he : ‖u.val‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [NumberField.FinitePlace.norm_def, hu,
      WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (WithZero.exp_ne_zero (a := (-1 : ℤ)))]
    change (↑((Ideal.absNorm v.asIdeal : ℝ≥0) ^ (-1 : ℤ)) : ℝ) = _
    simp
  have hN : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  rw [primeValue_uniformizer χ v (ht.unramified v) u hu, ht.local_value,
    he, Real.log_inv, neg_neg, Circle.coe_exp, Complex.ofReal_mul, Complex.natCast_log,
    Complex.cpow_def_of_ne_zero hN]
  congr 1
  ring

theorem IdelicPower.coefficient (ht : IdelicPower χ t) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → coeff χ J = (Ideal.absNorm J : ℂ) ^ ((t : ℂ) * Complex.I) := by
  refine induction_on_prime J ?_ ?_ ?_
  · exact fun h => (h rfl).elim
  · intro u hu _
    obtain rfl : u = ⊤ := by simpa using hu
    simp [coeff_top]
  · intro L p hL hp ih _
    let v : HeightOneSpectrum (𝓞 K) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hv : coeff χ p = (Ideal.absNorm p : ℂ) ^ ((t : ℂ) * Complex.I) :=
      (coeff_prime χ v).trans (ht.prime v)
    rw [coeff_mul, hv, ih hL, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

end SarnakK.Hecke