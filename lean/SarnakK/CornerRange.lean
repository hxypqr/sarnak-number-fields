module

public import SarnakK.SignBridgeProbes
public import SarnakK.TowerRanges
public import SarnakK.TowerCosts

/-!
# Uniform local detection along the two side ranges
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def RangeLocal (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ (η : ℕ → ℝ) (T : ℕ → ℕ), (∀ n, 0 < η n) ∧
      RealTowerBound (fun n => (η n)⁻¹) ∧ TowerBound T ∧
      ∀ n i, T n ≤ i → ∀ k ≤ u n, ∀ P ⊆ A.T (2^i), ∀ h, SideRange i h →
        LocalProbe e S k P (2^i*h) s (u n:ℝ)⁻¹ (η n)

end SarnakK.PrimeTransfer.MarkWave
