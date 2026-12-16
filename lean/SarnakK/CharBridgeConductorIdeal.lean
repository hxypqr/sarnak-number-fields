module

public import SarnakK.CharBridgeConvexity
public import SarnakK.CharBridgeContinuation

/-! # The local conductor exponents of a ray extension -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


open IsDedekindDomain UniqueFactorizationMonoid

/-- Least depths for the local unit filtration. This uses the multiplicative
valuation, so the level zero condition ranges over the whole local unit group. -/
def ConductorIdeal (χ : HeckeCharacter K) (f : Ideal (𝓞 K)) : Prop :=
  f ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K),
    IsLeast {n : ℕ | ∀ u ∈ (v.adicCompletionIntegers K).units,
      Valued.v (u.val - 1) ≤ WithZero.exp (-(n:ℤ)) →
        χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1} (multiplicity v.asIdeal f)

variable {χ : HeckeCharacter K} {b : ℕ} {φ : mixedEmbedding.mixedSpace K → ℂ}

theorem MatchesRay.local_unit (h : MatchesRay b φ χ) (ha : Angular φ)
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ)
    (hu : u ∈ (v.adicCompletionIntegers K).units)
    (hd : Valued.v (u.val - 1) ≤ v.intValuation (b : 𝓞 K)) :
    χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1 := by
  let a : finiteUnits K := ⟨_,local_mem_finiteUnits v u hu⟩
  have hm : a ∈ rayKernel K b := by
    refine (mem_rayKernel _ _).mpr fun w _ => ?_
    change Valued.v (Pi.mulSingle (M := fun t : HeightOneSpectrum (𝓞 K) => t.adicCompletion K)
      v (u : v.adicCompletion K) w - 1) ≤ _
    by_cases hw : w = v
    · subst w
      rw [Pi.mulSingle_eq_same]
      exact hd
    rw [Pi.mulSingle_eq_of_ne hw,sub_self,map_zero]
    exact zero_le
  have hp : Angular.projection K a = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  have he := h a hm
  rw [hp,ha.one,inv_one] at he
  exact Circle.ext he

theorem ConductorIdeal.dvd {f : Ideal (𝓞 K)} (h : ConductorIdeal χ f)
    (hb : 0 < b) (ha : Angular φ) (hr : MatchesRay b φ χ) :
    f ∣ Ideal.span {(b:𝓞 K)} := by
  have hn : (b : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hn' : Ideal.span {(b : 𝓞 K)} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hn
  refine (dvd_iff_multiplicity_le h.1 hn').mpr fun p hp => ?_
  let v : HeightOneSpectrum (𝓞 K) := ⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
  refine (h.2 v).2 ?_
  intro u hu hd
  exact hr.local_unit ha v u hu (by rw [v.intValuation_eq_exp_neg_multiplicity hn]; exact hd)

theorem ConductorIdeal.bound {f : Ideal (𝓞 K)} (h : ConductorIdeal χ f)
    (hb : 0 < b) (ha : Angular φ) (hr : MatchesRay b φ χ) :
    (Ideal.absNorm f : ℝ) ≤ (b:ℝ)^dK := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (h.dvd hb ha hr))
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank] at hd
  exact_mod_cast Nat.le_of_dvd (by positivity) hd

end SarnakK.Hecke