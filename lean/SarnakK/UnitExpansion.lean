module

public import SarnakK.UnitFibres

/-!
# From a periodized weight to the prime-ideal expansion

The remaining Fourier identity is stated on the unit group, with
explicit finite and angular multipliers. It is needed only for
generators coprime to the modulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K I : Type} [Field K] [NumberField K] {b : ℕ}

def unitMode {χ : HeckeCharacter K} (P : PrincipalData χ b)
    (f : ℝ → ℂ) (X : ℝ) (x : PrimeElement K) : ℂ :=
  (Real.log (Ideal.absNorm (primePlace x).asIdeal : ℝ) : ℂ) *
    (P.residue (reduceLabel K b x.val) * P.angular (arch K x.val)) *
    f ((Ideal.absNorm (primePlace x).asIdeal : ℝ) / X)

theorem unitMode_eq {χ : HeckeCharacter K} (P : PrincipalData χ b)
    (f : ℝ → ℂ) (X : ℝ) (x : PrimeElement K) (hu : IsUnit (reduceLabel K b x.val)) :
    unitMode P f X x = classTest χ 1 f X (primePlace x) := by
  have hp := (primeClass_generator_iff K (primePlace x)).mpr
    ⟨x.val,generator_nonzero x,rfl⟩
  have hv := (coeff_prime χ (primePlace x)).symm.trans (P.value _ (generator_nonzero x) hu)
  rw [classTest,ite_eq_left hp,primeTest,hv]
  rfl

theorem unit_expansion (χ : I → HeckeCharacter K) (P : ∀ i, PrincipalData (χ i) b)
    (f : I → ℝ → ℂ) (g : PrimeElement K → ℂ) {X r : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hcut : (b : ℝ) ^ Module.finrank ℚ K < r * X)
    (hs : ∀ i x, f i x ≠ 0 → r ≤ x)
    (hg : ∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0)
    (hu : ∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => unitMode (P i) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u)))
    (p : HeightOneSpectrum (𝓞 K)) :
    HasSum (fun i => classTest (χ i) 1 (f i) X p) (generatorSum g p) := by
  by_cases hp : primeClass K p = 1
  · obtain ⟨a,_,ha⟩ := (primeClass_generator_iff K p).mp hp
    let x : PrimeElement K := ⟨a,by rw [← ha]; exact p.prime⟩
    have he : p = primePlace x := HeightOneSpectrum.ext_iff.mpr ha
    rw [he, generatorSum_units]
    by_cases hx : IsUnit (reduceLabel K b x.val)
    · exact (hu x hx).congr_fun fun i => (unitMode_eq (P i) (f i) X x hx).symm
    have hzero (u : (𝓞 K)ˣ) : g (unitTranslate x u) = 0 := by
      apply hg
      change ¬ IsUnit (reduceLabel K b (x.val * (u : 𝓞 K)))
      rw [map_mul]
      exact fun h => hx (isUnit_of_dvd_unit (dvd_mul_right _ _) h)
    have hn : (Ideal.absNorm (primePlace x).asIdeal : ℝ) ≤ (b : ℝ) ^ Module.finrank ℚ K := by
      exact_mod_cast small_nonunit x hb hx
    have hz (i : I) : f i ((Ideal.absNorm (primePlace x).asIdeal : ℝ) / X) = 0 := by
      by_contra h
      exact (lt_of_le_of_lt hn hcut).not_ge ((le_div_iff₀ hX).mp (hs i _ h))
    simp [hzero,classTest,primeTest,hz]
  · simp [generatorSum_nonprincipal g p hp,classTest,hp]

end SarnakK.Hecke
