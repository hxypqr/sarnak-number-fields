module

public import SarnakK.GeneratorSum
public import SarnakK.ClassPole
public import SarnakK.ResidueUnits

/-!
# Prime generators, global units and the lower radial cutoff

A generator identifies the entire fibre over its prime ideal with the
global unit group. The cutoff b^D < r X keeps every prime ideal dividing
b out of the radial support, including the ramified primes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain SarnakK.ColourMatrix
open scoped Classical

variable {K I : Type} [Field K] [NumberField K]

theorem generator_nonzero (x : PrimeElement K) : x.val ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mpr x.property.ne_zero

theorem unit_span (x : PrimeElement K) (u : (𝓞 K)ˣ) :
    Ideal.span {x.val * (u : 𝓞 K)} = Ideal.span {x.val} :=
  (Ideal.span_singleton_eq_span_singleton.mpr (show Associated x.val (x.val * (u : 𝓞 K))
    from ⟨u,rfl⟩)).symm

def unitTranslate (x : PrimeElement K) (u : (𝓞 K)ˣ) : PrimeElement K :=
  ⟨x.val * (u : 𝓞 K),by rw [unit_span]; exact x.property⟩

theorem unit_place (x : PrimeElement K) (u : (𝓞 K)ˣ) :
    primePlace (unitTranslate x u) = primePlace x :=
  HeightOneSpectrum.ext_iff.mpr (unit_span x u)

theorem generatorSum_units (g : PrimeElement K → ℂ) (x : PrimeElement K) :
    generatorSum g (primePlace x) = ∑' u : (𝓞 K)ˣ, g (unitTranslate x u) := by
  let F : (𝓞 K)ˣ → ↥(primePlace ⁻¹' {primePlace x}) :=
    fun u => ⟨unitTranslate x u,unit_place x u⟩
  have hi : Function.Injective F := by
    intro u v he
    have h : x.val * (u : 𝓞 K) = x.val * (v : 𝓞 K) :=
      congrArg (fun y : ↥(primePlace ⁻¹' {primePlace x}) => y.val.val) he
    exact Units.ext (mul_left_cancel₀ (generator_nonzero x) h)
  have hs : Function.Surjective F := by
    rintro ⟨y,hy⟩
    change primePlace y = primePlace x at hy
    have h : Ideal.span {x.val} = Ideal.span {y.val} := congrArg
      (fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal) hy.symm
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
    exact ⟨u,Subtype.ext (Subtype.ext hu)⟩
  exact ((Equiv.ofBijective F ⟨hi,hs⟩).tsum_eq (fun y => g y.val)).symm

theorem generatorSum_nonprincipal (g : PrimeElement K → ℂ)
    (p : HeightOneSpectrum (𝓞 K)) (hp : primeClass K p ≠ 1) :
    generatorSum g p = 0 := by
  have hz (x : ↥(primePlace ⁻¹' {p})) : g x.val = 0 := by
    have h : primePlace x.val = p := x.property
    exact (hp ((primeClass_generator_iff K p).mpr
      ⟨x.val.val,generator_nonzero x.val,congrArg (fun q => q.asIdeal) h.symm⟩)).elim
  simp [generatorSum,hz]

theorem small_nonunit (x : PrimeElement K) {b : ℕ} (hb : 0 < b)
    (hu : ¬ IsUnit (reduceLabel K b x.val)) :
    Ideal.absNorm (primePlace x).asIdeal ≤ b ^ Module.finrank ℚ K := by
  obtain ⟨hp,hm⟩ := rationalBelow_spec x.property
  have hd : rationalBelow x.val ∣ b := by
    by_contra hn
    exact hu (prime_residue_unit x.property (hp.coprime_iff_not_dvd.mpr hn))
  have hdiv : x.val ∣ (b : 𝓞 K) :=
    dvd_trans (Ideal.mem_span_singleton.mp hm) (map_dvd (Nat.castRingHom (𝓞 K)) hd)
  have hn := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hdiv))
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hn
  exact Nat.le_of_dvd (pow_pos hb _) hn

end SarnakK.Hecke
