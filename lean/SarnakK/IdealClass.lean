module

public import SarnakK.Hecke

/-!
# Ideal classes of prime places

A fixed integral representative of the inverse class turns the
class condition into a generator condition for all primes at once.
In the principal class one can use the unit ideal.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

def primeClass (p : HeightOneSpectrum (𝓞 K)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩

theorem primeClass_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) :
    primeClass K p = 1 ↔ p.asIdeal.IsPrincipal :=
  ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero p.ne_bot)

theorem primeClass_generator_iff (p : HeightOneSpectrum (𝓞 K)) :
    primeClass K p = 1 ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ p.asIdeal = Ideal.span {a} := by
  rw [primeClass_eq_one_iff, Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_,ha⟩
    intro hz
    exact p.ne_bot (ha.trans (Ideal.span_singleton_eq_bot.mpr hz))
  · rintro ⟨a,_,ha⟩
    exact ⟨a,ha⟩

theorem primeClass_representative (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = c⁻¹ ∧
      ∀ p : HeightOneSpectrum (𝓞 K), primeClass K p = c ↔
        ∃ a : 𝓞 K, a ≠ 0 ∧ p.asIdeal * (J : Ideal (𝓞 K)) = Ideal.span {a} := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  refine ⟨J,hJ,fun p => ?_⟩
  have he : (ClassGroup.mk0 J)⁻¹ = c := by rw [hJ, inv_inv]
  rw [← he]
  exact ClassGroup.mk0_eq_mk0_inv_iff
    (I := ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩) (J := J)

end SarnakK.Hecke
