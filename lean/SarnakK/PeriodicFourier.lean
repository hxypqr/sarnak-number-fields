module

public import SarnakK.Sieve

/-!
# Additive Fourier expansion of a periodic weight

Descend the weight to the finite ring modulo its period, expand in the
complex character basis of the additive group, and pull the characters
back to the full ring of integers. This also treats nonunit classes.
-/

@[expose] public section
namespace SarnakK

open scoped Classical NumberField

/-- Exact decomposition into finitely many unit-modulus additive phases. -/
theorem periodic_fourier_finite {K : Type} [Field K] [NumberField K]
    {c : 𝓞 K → ℂ} (hc : PeriodicWeight c) :
    ∃ (ι : Type) (s : Finset ι) (b : ι → ℂ) (χ : ι → 𝓞 K → ℂ),
      (∀ j x y, χ j (x + y) = χ j x * χ j y) ∧
      (∀ j x, ‖χ j x‖ = 1) ∧
      (∀ j, PeriodicWeight (χ j)) ∧
      (∀ x, c x = ∑ j ∈ s, b j * χ j x) := by
  obtain ⟨d, hd, hper⟩ := hc
  let I := Ideal.span ({(d : 𝓞 K)} : Set (𝓞 K))
  have hI : I ≠ ⊥ := by
    unfold I
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hd.ne'
  let : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  let F (z : 𝓞 K ⧸ I) := c (Quotient.out z)
  have hrep (x : 𝓞 K) : c x = F (Ideal.Quotient.mk I x) := by
    let z := Ideal.Quotient.mk I x
    have hx : x - Quotient.out z ∈ I :=
      Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out z).symm
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
    change c x = c (Quotient.out z)
    rw [sub_eq_iff_eq_add'.mp hu, hper]
  refine ⟨AddChar (𝓞 K ⧸ I) ℂ, Finset.univ,
    fun j => (AddChar.complexBasis (𝓞 K ⧸ I)).repr F j,
    fun j x => j (Ideal.Quotient.mk I x), ?_, ?_, ?_, ?_⟩
  · intro j x y
    simp only [map_add, AddChar.map_add_eq_mul]
  · exact fun j x => j.norm_apply (Ideal.Quotient.mk I x)
  · intro j
    refine ⟨d, hd, fun n z => congrArg j (Ideal.Quotient.eq.mpr ?_)⟩
    rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · intro x
    rw [hrep x]
    have h := congrArg (fun g : (𝓞 K ⧸ I) → ℂ => g (Ideal.Quotient.mk I x))
      ((AddChar.complexBasis (𝓞 K ⧸ I)).sum_repr F).symm
    simpa only [AddChar.complexBasis_apply, Fintype.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h

theorem periodic_fourier {K : Type} [Field K] [NumberField K]
    {c : 𝓞 K → ℂ} (hc : PeriodicWeight c) :
    ∃ (ι : Type) (s : Finset ι) (b : ι → ℂ) (χ : ι → 𝓞 K → ℂ),
      (∀ j x y, χ j (x + y) = χ j x * χ j y) ∧
      (∀ j x, ‖χ j x‖ = 1) ∧
      (∀ x, c x = ∑ j ∈ s, b j * χ j x) := by
  obtain ⟨ι,s,b,χ,hχ,hu,_,he⟩ := periodic_fourier_finite hc
  exact ⟨ι,s,b,χ,hχ,hu,he⟩

end SarnakK
