module

public import SarnakK.HeckeBridgeFlagCatalogue

/-!
# Normalized signal detection and projected transport on a prime cell
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

/-- Detect a proper rational subgroup by a normalized vertical signal.
The family is fixed before the starting polynomial is given. -/
def Detections (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t b J Q : ℕ → ℕ, TowerBound t ∧ TowerBound b ∧ TowerBound J ∧ TowerBound Q ∧
      ∀ n L, t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
        ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (y : ∀ j, SubgroupModel F (m j)),
          Fintype.card I ≤ J n ∧ (∀ j, m j ≤ b n) ∧
          ∀ g, S.Signal e F.line L (shiftCost k s k) (u n) g →
            ∃ j, (y j).Detects L (Q n) g

/-- Transport on the projected polynomial groups. Both output
denominators are replaced by a common factorial multiple. -/
def ProjectedTransport (A : BallSupply K) (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t Y : ℕ → ℕ, TowerBound t ∧ TowerBound Y ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ p, Fintype (PrimeAlphabet P p)] {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k b : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → S.Projected S.base → k ≤ u n →
      ∀ (y : SubgroupModel F b), b ≤ u n →
      ∀ W r : ℕ, W ≤ u n → 0 < r → r ≤ u n →
        Nonempty (BaseList S y.T e P (2^i*h)
          (F.projectedSizes h W r) (F.projectedSizes (2^i*h) (Y n) (Y n).factorial)
          (y.V.projectedSizes h (Y n) (Y n).factorial) (ratio K i) (u n:ℝ)⁻¹ (Y n))

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
