module

public import NonNorm
public import SarnakK.TowerKModels

/-!
# The remaining inputs after the two functional equations

The result is over all number fields. All the external theorem
parameters are explicit. No assumption about analytic continuation
is used to build the two completed functional equations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem both_of_three_estimates
    (hi : InverseModels)
    (hv : Hypothesis K → Kai.OneBox K)
    (hd : ∀ s : ℕ, 2 ≤ s → Central.NonabelianEstimate dK (s^2)) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_models_nonabelian hi hv hd (nonNormCompletedEquation K) (dedekindEquation K)

theorem both_of_one_basis
    (hi : InverseModels)
    (hv : Hypothesis K → ∃ e : Coordinates K, Kai.CramerSaving e ∧
      ∀ s : ℕ, 2 ≤ s → PolynomialSpace.Horizontal.LineEstimate e (s^2)) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_models_lines hi hv (nonNormCompletedEquation K) (dedekindEquation K)

theorem both_of_lie_and_primes
    (hi : NilsequenceInverse) (hv : Kai.OneBox K)
    (hd : ∀ s : ℕ, 2 ≤ s → Central.NonabelianEstimate dK (s^2)) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_three_estimates hi.models (fun _ => hv) hd

theorem ordinary_and_uniform_of_three_estimates
    (hi : InverseModels)
    (hv : Kai.OneBox K)
    (hd : ∀ s : ℕ, 2 ≤ s → Central.NonabelianEstimate dK (s^2))
    (hK : Hypothesis K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  obtain ⟨hc,hs⟩ := both_of_three_estimates hi (fun _ => hv) hd
  exact ⟨hc hK,hs hK⟩

end SarnakK.Hecke
