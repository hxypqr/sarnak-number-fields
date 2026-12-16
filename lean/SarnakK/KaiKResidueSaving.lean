module

public import SarnakK.MixedKKaiBudget
public import SarnakK.MixedKKaiPlain

/-!
# Uniform estimates for residue classes in translated cubes
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def ResidueSaving (e : Coordinates K) : Prop :=
  ∃ v : ℝ, 0 < v ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ budget N v →
    ∀ (z a : 𝓞 K) (l : ℕ), (∀ t ∈ cube e l, z+t ∈ centredBox e N) →
      ‖∑ t ∈ cube e l with (q:𝓞 K) ∣ (z+t)-a, (remainder N (z+t):ℂ)‖ ≤
        saving N v * boxSize e N

end SarnakK.PrimeClasses.Kai.Vaughan
