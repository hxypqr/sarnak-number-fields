module

public import SarnakK.IdealClass

/-!
# The class product on principal idèles

The multiplicative valuation of a uniformizer is `exp (-1)`. Hence
the prime ideal exponent is the negative logarithm of the valuation.
We pass the fractional ideal factorization through the class map only
after recording finite support in the group of fractional ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain FractionalIdeal Function
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

theorem principal_count (v : HeightOneSpectrum (𝓞 K)) (x : K) (hx : x ≠ 0) :
    count K v (spanSingleton (𝓞 K)⁰ x) = -(WithZero.log (v.valuation K x) : ℤ) := by
  obtain ⟨n,d,rfl⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ x
  have hn : n ≠ 0 := by
    intro he
    rw [he, IsFractionRing.mk'_eq_div, map_zero, zero_div] at hx
    exact hx rfl
  have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have h0 : spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) ≠ 0 :=
    spanSingleton_ne_zero_iff.mpr hx
  have hi : spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ↑(Ideal.span {n} : Ideal (𝓞 K)) := by
    rw [coeIdeal_span_singleton, ← map_mul]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [count_well_defined K v h0 hi,
    v.valuation_of_mk' (K := K), v.intValuation_if_neg hn, v.intValuation_if_neg hd,
    ← WithZero.exp_sub, WithZero.log_exp]
  ring

theorem fractional_class_prod (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), primeClass K v ^ count K v I.val) =
      ClassGroup.mk K I := by
  let P (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let f (v : HeightOneSpectrum (𝓞 K)) := P v ^ count K v I.val
  have hf : HasFiniteMulSupport f := by
    refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I.val)).subset ?_
    intro v hv hz
    exact hv (by simp only [f, hz, zpow_zero])
  have hI : (∏ᶠ v, f v) = I := by
    apply Units.coeHom_injective (M := FractionalIdeal (𝓞 K)⁰ K)
    rw [(Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)).map_finprod hf]
    simp only [f, P, Units.coeHom_apply, Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero
  calc
    _ = ∏ᶠ v, ClassGroup.mk K (f v) := by
      apply finprod_congr
      intro v
      simp only [f, P, map_zpow, ClassGroup.mk_mk0, primeClass]
    _ = ClassGroup.mk K I := by rw [← (ClassGroup.mk (R := 𝓞 K) K).map_finprod hf, hI]

theorem principal_class_prod (x : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      primeClass K v ^ (-(WithZero.log (v.valuation K (x : K)) : ℤ))) = 1 := by
  have h := fractional_class_prod K (toPrincipalIdeal (𝓞 K) K x)
  simp only [coe_toPrincipalIdeal, principal_count K _ _ x.ne_zero] at h
  rw [h, ClassGroup.mk_eq_one_iff]
  exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end SarnakK.Hecke
