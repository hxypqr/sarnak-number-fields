module

public import SarnakK.AnalyticKFlow

/-!
# Matching finite conductor normalizations

The normalized absolute value condition of Rogerhu12/hecke-seven-eighths,
commit c77efa9237c4635ed61933fbca98722c359c984a, is given in
`src/HeckeGeneral/Characters/LocalConductor.lean` 70–74, 109–154.
Its prime exponents are counts of normalized factors by
`src/HeckeGeneral/Arithmetic/IdealFactorization.lean` 26–32.
We prove the equivalence with `ConductorIdeal`, including the depth-zero case.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical NNReal

variable {K : Type} [Field K] [NumberField K]

theorem norm_depth_iff (v : HeightOneSpectrum (𝓞 K)) (u : v.adicCompletion K) (n : ℕ) :
    ‖u‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n ↔
      Valued.v u ≤ WithZero.exp (-(n : ℤ)) := by
  have hi := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [NumberField.FinitePlace.norm_def,
    ← (WithZeroMulInt.toNNReal_strictMono hi).le_iff_le (a := Valued.v u),
    WithZeroMulInt.toNNReal_neg_apply hi.ne_zero (WithZero.exp_ne_zero (a := -(n : ℤ)))]
  rw [WithZero.log_exp,zpow_neg,zpow_natCast,inv_pow]
  norm_cast

def NormDepth (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) : ℕ → Prop
  | 0 => IsUnramifiedAt χ v
  | n+1 => ∀ u : (v.adicCompletion K)ˣ, ‖u.val - 1‖ ≤
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ (n+1) →
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1

theorem norm_depth_unit_iff (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    NormDepth χ v n ↔ ∀ u ∈ (v.adicCompletionIntegers K).units,
      Valued.v (u.val - 1) ≤ WithZero.exp (-(n:ℤ)) →
        χ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = 1 := by
  cases n with
  | zero =>
    refine ⟨fun h u hu _ => h u hu, fun h u hu => h u hu ?_⟩
    simp only [Nat.cast_zero,neg_zero,WithZero.exp_zero]
    exact Valued.v.map_sub_le
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu).le
      (map_one _).le
  | succ n =>
    refine ⟨fun h u _ hu => h u ((norm_depth_iff v _ _).mpr hu), ?_⟩
    intro h u hu
    have hv := (norm_depth_iff v _ _).mp hu
    refine h u (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr ?_) hv
    have ht : Valued.v (u.val - 1) < Valued.v (1 : v.adicCompletion K) :=
      hv.trans_lt (by rw [map_one,← WithZero.exp_zero,WithZero.exp_lt_exp]; omega)
    exact (Valued.v.map_eq_of_sub_lt ht).trans (map_one _)

def NormConductor (χ : HeckeCharacter K) (f : Ideal (𝓞 K)) : Prop :=
  f ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K),
    IsLeast {n : ℕ | NormDepth χ v n} ((normalizedFactors f).count v.asIdeal)

theorem norm_conductor_iff (χ : HeckeCharacter K) (f : Ideal (𝓞 K)) :
    NormConductor χ f ↔ ConductorIdeal χ f := by
  refine and_congr_right fun hf => forall_congr' fun v => ?_
  rw [HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hf v]
  simp only [norm_depth_unit_iff]

end SarnakK.Hecke
