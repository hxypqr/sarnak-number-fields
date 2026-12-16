module

public import SarnakK.SignBridgeLiftToll
public import SarnakK.RowSignRound

/-!
# Uniform lifting budget with a round-independent degree floor
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet

def CostScheme (a : ℕ) : Prop :=
  ∀ {n N W k J b d : ℕ} {L C ε t M : ℝ},
    1000 ≤ M → (W:ℝ) ≤ M → (k:ℝ) ≤ M → 0 < J → (J:ℝ) ≤ M →
    (b:ℝ) ≤ M → (d:ℝ) ≤ M → 0 < C → C ≤ M → 0 < t → t⁻¹ ≤ M →
    (M*((n:ℝ)+1))^a ≤ N → (M*((n:ℝ)+1))^a ≤ L →
    0 ≤ ε → ε ≤ ((M*((n:ℝ)+1))^a)⁻¹ →
    ∃ σ δ : ℝ, RoundBudget L C ε t σ δ n ∧
      Toll N W k J b d σ (firstDegree C (t/2)/2) (layerDegree C (t/2) σ/2)
        (seedFloor C (t/2) σ/2) C ε δ ∧
      1 ≤ layerDegree C (t/2) σ * M^a

end SarnakK.SimLift
