module

public import SarnakK.HeckePrimeSeries

/-! # Termwise integration of the prime-power series on a vertical line -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def smoothTerm (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ) (q : PrimeIndex K) : ℂ :=
  (powerLog q : ℂ) * coeff χ (powerIdeal q) * f ((Ideal.absNorm (powerIdeal q) : ℝ) / X)

theorem coeff_prime (χ : HeckeCharacter K) (p : HeightOneSpectrum (𝓞 K)) :
    coeff χ p.asIdeal = primeValue χ p := by
  rw [coeff, ite_eq_right p.ne_bot, normalizedFactors_irreducible p.irreducible,
    normalize_eq p.asIdeal, Multiset.map_singleton, Multiset.prod_singleton,
    dite_eq_left (show p.asIdeal.IsPrime ∧ p.asIdeal ≠ ⊥ from ⟨p.isPrime,p.ne_bot⟩)]

theorem coeff_power (χ : HeckeCharacter K) (q : PrimeIndex K) :
    coeff χ (powerIdeal q) = (primeValue χ q.1) ^ (q.2 + 1) := by
  rcases q with ⟨p,n⟩
  change coeff χ (p.asIdeal ^ (n+1)) = (primeValue χ p) ^ (n+1)
  induction n with
  | zero => simpa using coeff_prime χ p
  | succ n ih => rw [pow_succ _ (n+1), coeff_mul, ih, coeff_prime, pow_succ _ (n+1)]

theorem powerNorm_pos (q : PrimeIndex K) : 0 < Ideal.absNorm (powerIdeal q) :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (show powerIdeal q ≠ ⊥ from pow_ne_zero _ q.1.ne_bot))

private theorem countable_places (K : Type) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  let : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ =>
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) n).countable)).mono ?_
  intro p _
  exact Set.mem_iUnion.mpr ⟨Ideal.absNorm p.asIdeal,le_refl (Ideal.absNorm p.asIdeal)⟩

theorem Regularized.integral_prime_series (D : Regularized χ) (s : ℝ → ℂ)
    (hs : Continuous s) (h0 : 1 < (s 0).re) (hline : ∀ y, (s y).re = (s 0).re)
    (w : ℝ → ℂ) (hw : Integrable w) :
    HasSum (fun q => ∫ y, w y * powerTerm χ (s y) q)
      (∫ y, w y * (-logDeriv D.f (s y))) := by
  let : Countable (HeightOneSpectrum (𝓞 K)) := countable_places K
  have hsum := (D.prime_power_series (s 0) h0).summable.norm
  refine hasSum_integral_of_dominated_convergence
    (F := fun q y => w y * powerTerm χ (s y) q)
    (fun q y => ‖w y‖ * ‖powerTerm χ (s 0) q‖) ?_ ?_ ?_ ?_ ?_
  · intro q
    have hc : Continuous (fun y => powerTerm χ (s y) q) := by
      unfold powerTerm idealTerm
      exact continuous_const.mul (continuous_const.mul (hs.neg.const_cpow
        (.inl (Nat.cast_ne_zero.mpr (powerNorm_pos q).ne'))))
    exact hw.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · intro q
    refine ae_of_all _ fun y => ?_
    simp [powerTerm, idealTerm, Complex.norm_natCast_cpow_of_pos (powerNorm_pos q), hline y]
  · exact ae_of_all _ fun y => hsum.mul_left ‖w y‖
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · exact ae_of_all _ fun y => (D.prime_power_series (s y) (by rw [hline y]; exact h0)).mul_left _

end SarnakK.Hecke
