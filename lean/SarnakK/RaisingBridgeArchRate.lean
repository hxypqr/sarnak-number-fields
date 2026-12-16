module

public import SarnakK.RaisingBridgeArchWitness
public import SarnakK.RaisingBridgeGraphTower

/-!
# The quantitative input for eliminating a common character

The upper test may vary with all parameters. Its oscillation is
measured at the reciprocal of the smaller prime scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def markSecond (A : BallSupply K) (P : Finset (𝓞 K)) (J u : ℕ) : ℝ :=
  Real.sqrt ((1 + J / realMass P)^J * (1+1 / realMass (A.T (2^u))))

def movingLoss (A : BallSupply K) (P : Finset (𝓞 K)) (J i u H D : ℕ)
    (C₀ C X : ℝ) : ℝ :=
  let ρ := ((2:ℝ)^i)⁻¹
  C₀*C^2*(ρ + (D:ℝ)*ρ + Real.sqrt (ρ + (H:ℝ)⁻¹))*markSecond A P J u * X^dK

def ArchInput (A : BallSupply K) (a b B J : ℕ) (L : ℝ) (R : ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
    ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
    ∀ α, CommonPhase α X R → ∀ D : ℕ, D^M ≤ 2^i → ∀ C : ℝ, 1 ≤ C →
      MovingEstimate (fun n => level P (smoothMark A (stripBump A u) u) J n * α n)
        L X H C D ((2:ℝ)^i)⁻¹ (movingLoss A P J i u H D C₀ C X)

end SarnakK.PrimeTransfer
