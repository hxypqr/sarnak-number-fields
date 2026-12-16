module

public import SarnakK.HeckeBridgeMatchedInput
public import SarnakK.RaisingBridgeTop

/-!
# Quantitative top estimates on the matched ranges

A single pair of exponents is chosen before the varying cut counts
and accuracies. The threshold may grow with them at the rate allowed
by the iteration.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

def TowerTopCells (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ L : ℝ, 1 < L → ∀ D : ℕ, 1 < D → ∃ B J : ℕ, D ≤ B ∧ 2 ≤ J ∧
    ∀ k : ℕ → ℕ, TowerBound k →
    ∀ ξ c ε : ℕ → ℝ, (∀ n, 0 < ξ n) → (∀ n, 0 < c n) → (∀ n, 0 < ε n) →
    RealTowerBound (fun n => (c n)⁻¹) → RealTowerBound (fun n => (ε n)⁻¹) →
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m t : ℕ, T m ≤ t →
      ∀ h : ℕ, (∃ a : ℕ, h = 2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t →
      D^7 ≤ t → ∀ Y : ℝ, MatchedScale K D t Y →
      ∀ i ∈ Finset.Ico t (D*t), ∀ P, A.Cell i (ξ m) (c m) P →
      ∀ X ∈ cutMesh e S (k m) (2^J*(8*L)) Y (towerSide i h (J-1)),
      ∀ u ∈ Finset.Ico (B*t) (D*(B*t)), |totalPair P (A.T (2^u)) J X| ≤ ε m

end SarnakK.PrimeTransfer
