module

public import Arithmetic
public import SarnakK.TowerKDetected

/-!
# Two remaining arithmetic inputs over an arbitrary number field

The functional equations and the all-order graph detection theorem are
used here through their proved forms. The Hecke zero-free hypothesis
remains inside both manuscript statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K]

theorem both_of_two_estimates (hi : InverseModels)
    (hp : Hypothesis K → Kai.OneBox K) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_models_and_primes hi hp (nonNormCompletedEquation K) (dedekindEquation K)

theorem both_of_inverse_and_prime_nil {e : Coordinates K} (hi : NilsequenceInverse)
    (hp : Hypothesis K → Kai.PrimeNil e) : Theorem12 K ∧ Theorem11 K :=
  both_of_nil_estimates hi hp (nonNormCompletedEquation K) (dedekindEquation K)

theorem uniform_of_two_estimates (hi : InverseModels) (hp : Kai.OneBox K)
    (hz : ZeroFreeGerms K) : ∀ e : Coordinates K, UniformSarnak e :=
  (both_of_two_estimates hi (fun _ => hp)).2 ((zeroFree_iff_hypothesis K).mp hz)

theorem ordinary_and_uniform_of_two_estimates
    (hi : InverseModels) (hp : Kai.OneBox K) (hK : Hypothesis K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) :=
  ordinary_and_uniform_of_models hi hp (nonNormCompletedEquation K) (dedekindEquation K) hK

end SarnakK.Hecke
