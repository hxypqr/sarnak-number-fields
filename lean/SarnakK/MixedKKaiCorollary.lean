module

public import SarnakK.MixedKKaiModel
public import SarnakK.MixedKKaiPrincipal

/-!
# The prime cube estimate from one full-box Gowers estimate

The model is the principal Cramér weight at the dyadic cutoff with
`cutoff_range`. The weighted counts and the Euler-factor calculation are
internal. The hypothesis `CramerSaving` records the remaining Gowers input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


/-- The full-box estimate of W. Kai, arXiv:2306.16983, Corollary 9.2,
for the ring of integers, with `Q = cutoff N + 1` in the paper's convention. -/
def CramerSaving (e : Coordinates K) : Prop :=
  BoxSaving e (fun N => primeModel K (cutoff N))

theorem CramerSaving.quantitative {e : Coordinates K} (h : CramerSaving e) :
    QuantitativeKai e := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  refine BoxSaving.quantitative e h (cramer_counts e) (max 2 k) ?_
  filter_upwards [principal_polylog e,hk,cutoff_le,logN_tendsto.eventually
    (eventually_ge_atTop 1)] with N h₁ h₂ h₃ h₄ x hx
  exact ⟨(h₁ x hx).trans (pow_le_pow_right₀ h₄ (le_max_left _ _)),
    (h₂ _ h₃ x).trans (pow_le_pow_right₀ h₄ (le_max_right _ _))⟩

end SarnakK.PrimeClasses.Kai
