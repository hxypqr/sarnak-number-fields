module

public import SarnakK.TowerKModels
public import SarnakK.DetectKDetection
public import SarnakK.MixedKKaiNil

/-!
# The two arithmetic inputs after proving horizontal detection

The proof of the one-parameter estimate is internal at every degree.
Only a single integral basis is used to test the prime weight.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K]

theorem unconditional_windows (e : Coordinates K) : ComparisonWindows e :=
  comparison_windows e (fun s => OneParameter.central e (s*s))

theorem both_of_models_and_primes (hi : InverseModels)
    (hp : Hypothesis K → Kai.OneBox K)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  refine both_of_models_lines hi (fun hK => ?_) hn hz
  obtain ⟨e,h⟩ := hp hK
  exact ⟨e,h,fun s _ => OneParameter.line e (s^2)⟩

theorem both_of_nil_estimates {e : Coordinates K} (hi : NilsequenceInverse)
    (hp : Hypothesis K → Kai.PrimeNil e)
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_models_and_primes hi.models (fun hK => (hp hK).oneBox hK hi) hn hz

theorem ordinary_and_uniform_of_models (hi : InverseModels)
    (hp : Kai.OneBox K) (hn : NonNormCompletedEquation K) (hz : DedekindEquation K)
    (hK : Hypothesis K) :
    (∀ e : Coordinates K, OrdinaryChowla e) ∧ (∀ e : Coordinates K, UniformSarnak e) := by
  obtain ⟨hc,hs⟩ := both_of_models_and_primes hi (fun _ => hp) hn hz
  exact ⟨hc hK,hs hK⟩

end SarnakK.Hecke
