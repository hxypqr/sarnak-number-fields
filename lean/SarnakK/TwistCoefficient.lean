module

public import SarnakK.UnramifiedTwist
public import SarnakK.HeckeDistant

/-!
# Class twists on integral ideals

Extend the local identity multiplicatively, including ideals containing
a ramified factor. In particular every twist has the original values on
principal ideals, as needed in the norm-character test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.ClassMap
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] (C : ClassMap K)
  (χ : HeckeCharacter K) (ψ : AddChar (Additive (ClassGroup (𝓞 K))) ℂ)

theorem twist_coeff (J : (Ideal (𝓞 K))⁰) :
    coeff (C.twist χ ψ) J.val = coeff χ J.val * ψ (Additive.ofMul (ClassGroup.mk0 J)) := by
  suffices ∀ I : Ideal (𝓞 K), ∀ h : I ∈ (Ideal (𝓞 K))⁰,
      coeff (C.twist χ ψ) I = coeff χ I * ψ (Additive.ofMul (ClassGroup.mk0 ⟨I,h⟩)) from
    this J.val J.property
  intro I
  refine induction_on_prime I ?_ ?_ ?_
  · exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp h rfl).elim
  · intro u hu
    obtain rfl : u = ⊤ := by simpa using hu
    intro h
    have he := (ClassGroup.mk0_eq_one_iff h).mpr
      (by rw [Submodule.isPrincipal_iff]; exact ⟨(1 : 𝓞 K),Ideal.span_singleton_one.symm⟩)
    rw [coeff_top, coeff_top, he, show Additive.ofMul (1 : ClassGroup (𝓞 K)) = 0 from rfl,
      ψ.map_zero_eq_one, mul_one]
  · intro L p hL hp ih h
    let q : HeightOneSpectrum (𝓞 K) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    let P : (Ideal (𝓞 K))⁰ := ⟨p, mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
    let A : (Ideal (𝓞 K))⁰ := ⟨L, mem_nonZeroDivisors_of_ne_zero hL⟩
    have ht : coeff (C.twist χ ψ) p = coeff χ p * ψ (Additive.ofMul (ClassGroup.mk0 P)) := by
      change coeff (C.twist χ ψ) q.asIdeal = coeff χ q.asIdeal * ψ (Additive.ofMul (primeClass K q))
      rw [coeff_prime, coeff_prime, C.twist_value]
    have he : ClassGroup.mk0 ⟨p * L,h⟩ = ClassGroup.mk0 P * ClassGroup.mk0 A :=
      map_mul ClassGroup.mk0 P A
    have hm : ψ (Additive.ofMul (ClassGroup.mk0 P * ClassGroup.mk0 A)) =
        ψ (Additive.ofMul (ClassGroup.mk0 P)) * ψ (Additive.ofMul (ClassGroup.mk0 A)) :=
      ψ.map_add_eq_mul (Additive.ofMul (ClassGroup.mk0 P)) (Additive.ofMul (ClassGroup.mk0 A))
    rw [coeff_mul, coeff_mul, ht, ih A.property, he, hm]
    exact mul_mul_mul_comm _ _ _ _

theorem twist_principal (x : 𝓞 K) (hx : x ≠ 0) :
    coeff (C.twist χ ψ) (Ideal.span {x}) = coeff χ (Ideal.span {x}) := by
  have h : Ideal.span ({x} : Set (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hx)
  have he := (ClassGroup.mk0_eq_one_iff h).mpr (by rw [Submodule.isPrincipal_iff]; exact ⟨x,rfl⟩)
  have ht := C.twist_coeff χ ψ ⟨Ideal.span {x},h⟩
  rw [he, show Additive.ofMul (1 : ClassGroup (𝓞 K)) = 0 from rfl,
    ψ.map_zero_eq_one, mul_one] at ht
  exact ht

end SarnakK.Hecke.ClassMap
