module

public import SarnakK.SmoothClass

/-!
# Reassembling sums over prime generators

The sums over all generators of a prime ideal are the individual
fibres. A common compact radial support leaves only finitely many
ideals. Thus pointwise convergence on each fibre is enough to
interchange the ideal and frequency sums.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set
open scoped Classical

abbrev PrimeElement (K : Type) [Field K] [NumberField K] :=
  {x : 𝓞 K // Prime (Ideal.span {x})}

variable {K I : Type} [Field K] [NumberField K]

def primePlace (x : PrimeElement K) : HeightOneSpectrum (𝓞 K) :=
  ⟨Ideal.span {x.val},Ideal.isPrime_of_prime x.property,x.property.ne_zero⟩

def generatorSum (g : PrimeElement K → ℂ) (p : HeightOneSpectrum (𝓞 K)) : ℂ :=
  ∑' x : primePlace ⁻¹' {p}, g x.val

theorem generatorSum_total {g : PrimeElement K → ℂ} (hg : Summable g) :
    HasSum (generatorSum g) (∑' x, g x) :=
  hg.hasSum.tsum_fiberwise primePlace

theorem finite_prime_window (K : Type) [Field K] [NumberField K] (U : ℝ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p : HeightOneSpectrum (𝓞 K), (Ideal.absNorm p.asIdeal : ℝ) ≤ U → p ∈ S := by
  have hj : Function.Injective (fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal) :=
    fun _ _ h => HeightOneSpectrum.ext_iff.mpr h
  have h := Set.Finite.preimage hj.injOn
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌈U⌉₊)
  refine ⟨h.toFinset,fun p hp => h.mem_toFinset.mpr ?_⟩
  exact (Nat.cast_le (α := ℝ)).mp (hp.trans (Nat.le_ceil U))

theorem generator_modes (χ : I → HeckeCharacter K) (f : I → ℝ → ℂ)
    {X R : ℝ} (hX : 0 < X)
    (hs : ∀ i x, f i x ≠ 0 → x ≤ R)
    (g : PrimeElement K → ℂ) (hg : Summable g)
    (hf : ∀ p, HasSum (fun i => classTest (χ i) 1 (f i) X p) (generatorSum g p)) :
    HasSum (fun i => ∑' p, classTest (χ i) 1 (f i) X p) (∑' x, g x) := by
  obtain ⟨S,hS⟩ := finite_prime_window K (R * X)
  have hz (p) (hp : p ∉ S) (i : I) : classTest (χ i) 1 (f i) X p = 0 := by
    have he : f i ((Ideal.absNorm p.asIdeal : ℝ) / X) = 0 := by
      by_contra h
      exact hp (hS p ((div_le_iff₀ hX).mp (hs i _ h)))
    simp [classTest, primeTest, he]
  have hzero (p) (hp : p ∉ S) : generatorSum g p = 0 := by
    rw [← (hf p).tsum_eq]
    simp [hz p hp]
  have ht := hasSum_sum (s := S) (f := fun p i => classTest (χ i) 1 (f i) X p)
    (a := generatorSum g) (fun p _ => hf p)
  rw [← (generatorSum_total hg).tsum_eq, tsum_eq_sum hzero]
  exact ht.congr_fun (fun i => tsum_eq_sum (fun p hp => hz p hp i))

end SarnakK.Hecke
