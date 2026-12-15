module

public import SarnakK.Converse
public import SarnakK.Cutoff

/-!
# The arithmetic reductions and the remaining direction of recovery

The reverse implication concerns the iterated local condition only. Its
proof fixes the side of the box before increasing the ambient scale.
-/

@[expose] public section
namespace SarnakK
open Filter
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

theorem theorem12_iff_even :
    Theorem12 K ↔ (Hecke.Hypothesis K → ∀ e : Coordinates K, EvenLiouville e) :=
  ⟨fun h hK e => (ordinary_iff_even e).mp (h hK e),
   fun h hK e => (ordinary_iff_even e).mpr (h hK e)⟩

theorem evenRecovery_iff_equivalence :
    EvenRecovery K ↔ ∀ e : Coordinates K, LocalUniformity e ↔ OrdinaryChowla e :=
  ⟨fun h e => ⟨fun hu => (ordinary_iff_even e).mpr (h e hu), localUniformity_of_ordinaryChowla⟩,
   fun h e hu => (ordinary_iff_even e).mp ((h e).mp hu)⟩

/-- The precise short-box outstanding estimate, dropping only degenerate
cubes in the numerator. The side still varies with the ambient scale. -/
theorem shortBoxTarget_iff_distinct :
    ShortBoxTarget K ↔ (Hecke.Hypothesis K → ∀ e : Coordinates K,
       ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → ShortBoxDecay (distinctMoment e s L)) :=
  ⟨fun h hK e => (shortBoxInput_iff_distinctMoments e).mp (h hK e),
   fun h hK e => (shortBoxInput_iff_distinctMoments e).mpr (h hK e)⟩

/-- A fixed-order route through the harmonic slices. Both substantive
hypotheses are arguments of this theorem. -/
theorem both_of_distinct_and_sliced
    (hshort : Hecke.Hypothesis K → ∀ e : Coordinates K,
      ∀ s : ℕ, 2 ≤ s → ∀ L : ℝ, 1 < L → ShortBoxDecay (distinctMoment e s L))
    (hrec : SlicedRecovery K) : Theorem12 K ∧ Theorem11 K :=
  both_of_even_recovery (shortBoxTarget_iff_distinct.mpr hshort)
    (evenRecovery_of_recovery (recovery_of_sliced hrec))

end SarnakK
