module

public import SarnakK.PhaseKLifts

/-!
# Scalar phase comparisons on both ends of an edge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K



local notation "J" => Fin (Module.finrank ℚ K)
variable {I P : Finset (𝓞 K)}

/-- A comparison for one choice of denominator, on both pullback windows
so that the chosen direction can be reversed. -/
def ScalarEdge (e : Coordinates K) (U : ↥I → MvPolynomial J ℝ) (h : ℝ)
    (s D p q : ℕ) (a : (↥I × ↥P) × (↥I × ↥P)) : Prop :=
  0 < q ∧ q ≤ D^p ∧ ∃ Q : MvPolynomial J ℤ, Q.totalDegree ≤ s ∧
    ∀ t : J → ℝ, (‖timeMul e a.1.2.val t - rawTime e a.1.1.val‖ ≤ h ∨
      ‖timeMul e a.2.2.val t - rawTime e a.2.1.val‖ ≤ h) →
      |(q:ℝ) * (eval (timeMul e a.1.2.val t) (U a.1.1) -
        eval (timeMul e a.2.2.val t) (U a.2.1)) - intEval Q t| ≤ (D:ℝ)^p

end SarnakK.SimLift
