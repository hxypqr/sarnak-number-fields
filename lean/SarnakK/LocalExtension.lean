module

public import SarnakK.OpenExtension
public import SarnakK.HeckeDistant

/-!
# Local values of extended characters

At an unramified place the local value is independent of the chosen
uniformizer. To evaluate it from an open-subgroup prescription, one
can replace the local idèle by any representative in that subgroup
modulo principal idèles.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem local_uniformizer (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a : (v.adicCompletion K)ˣ, Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨a,ha⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  have h0 : a ≠ 0 := (Valuation.ne_zero_iff _).mp (ne_of_eq_of_ne ha WithZero.coe_ne_zero)
  exact ⟨Units.mk0 a h0,ha⟩

theorem primeValue_uniformizer (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (hψ : IsUnramifiedAt ψ v) (a : (v.adicCompletion K)ˣ)
    (ha : Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    primeValue ψ v = (ψ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v a) : ℂ) := by
  unfold primeValue
  split
  next h =>
    let b := Classical.choose h.2
    have hb : Valued.v (b : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
      Classical.choose_spec h.2
    have hu : b / a ∈ (v.adicCompletionIntegers K).units := by
      apply HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
      change Valued.v ((b / a : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1
      rw [Units.val_div_eq_div_val, Valuation.map_div, hb.trans ha.symm]
      exact div_self ((Valuation.ne_zero_iff _).mpr a.ne_zero)
    have he := hψ _ hu
    rw [map_div, map_div, div_eq_one] at he
    exact congrArg (fun z : Circle => (z : ℂ)) he
  next hn => exact (hn ⟨hψ,a,ha⟩).elim

theorem primeValue_one (v : HeightOneSpectrum (𝓞 K)) :
    primeValue (1 : HeckeCharacter K) v = 1 := by
  obtain ⟨a,ha⟩ := local_uniformizer v
  exact primeValue_uniformizer 1 v (fun _ _ => rfl) a ha

theorem coeff_one (J : Ideal (𝓞 K)) : J ≠ ⊥ → coeff (1 : HeckeCharacter K) J = 1 := by
  refine induction_on_prime J ?_ ?_ ?_
  · exact fun h => (h rfl).elim
  · intro u hu _
    obtain rfl : u = ⊤ := by simpa using hu
    exact coeff_top _
  · intro L p hL hp ih _
    let v : HeightOneSpectrum (𝓞 K) := ⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
    have hv : coeff (1 : HeckeCharacter K) p = 1 := (coeff_prime 1 v).trans (primeValue_one v)
    rw [coeff_mul,hv,one_mul]
    exact ih hL

/-- The hypotheses on the subgroup describe local units and a single
uniformizer representative, with the latter allowed a principal correction. -/
theorem primeValue_of_extension {U : Subgroup (IdeleGroup (𝓞 K) K)} (χ : U →ₜ* Circle)
    (ψ : HeckeCharacter K) (he : ∀ u : U,
      ψ (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) u) = χ u)
    (v : HeightOneSpectrum (𝓞 K))
    (hu : ∀ z ∈ (v.adicCompletionIntegers K).units, ∃ u : U,
      (u : IdeleGroup (𝓞 K) K) = IdeleGroup.ofAdicCompletion (𝓞 K) K v z ∧ χ u = 1)
    (a : (v.adicCompletion K)ˣ)
    (ha : Valued.v (a : v.adicCompletion K) = WithZero.exp (-1 : ℤ))
    (u : U) (hr : IdeleGroup.ofAdicCompletion (𝓞 K) K v a / (u : IdeleGroup (𝓞 K) K) ∈
      IdeleGroup.principalSubgroup (𝓞 K) K) :
    primeValue ψ v = (χ u : ℂ) := by
  let P := IdeleGroup.principalSubgroup (𝓞 K) K
  let q := QuotientGroup.mk' P
  have hn : IsUnramifiedAt ψ v := by
    intro z hz
    obtain ⟨w,hw,hw'⟩ := hu z hz
    change ψ (q (IdeleGroup.ofAdicCompletion (𝓞 K) K v z)) = 1
    rw [← hw]
    exact (he w).trans hw'
  have hq : q (IdeleGroup.ofAdicCompletion (𝓞 K) K v a) = q u := by
    apply div_eq_one.mp
    rw [← map_div]
    exact (QuotientGroup.eq_one_iff (N := P) _).mpr hr
  rw [primeValue_uniformizer ψ v hn a ha]
  change (ψ (q (IdeleGroup.ofAdicCompletion (𝓞 K) K v a)) : ℂ) = _
  rw [hq]
  exact congrArg (fun z : Circle => (z : ℂ)) (he u)

end SarnakK.Hecke
