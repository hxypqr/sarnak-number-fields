module

public import SarnakK.HeckeBridgeRealBounds
public import SarnakK.RaisingBridgeLong

/-!
# Uniform thresholds for approximation on tower levels

The index parameterizes complexity, density and accuracy. A common
threshold works simultaneously for every level up to a fixed height.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def TowerCellCutApproximation (A : BallSupply K) (e : Coordinates K)
    (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ (k : ℕ → ℕ) (J : ℕ), TowerBound k → (∀ n, 2*dK ≤ k n) →
    ∀ c t : ℕ → ℝ, (∀ n, 0 < c n) → (∀ n, 0 < t n) →
      RealTowerBound (fun n => (c n)⁻¹) → RealTowerBound (fun n => (t n)⁻¹) →
        ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ n i : ℕ, T n ≤ i → ∀ j : ℕ, j ≤ J →
          ∀ {P : Finset (𝓞 K)} {ξ : ℝ} {h : ℕ},
            A.Cell i ξ (c n) P → (∃ m : ℕ, h = 2^m) → (i+1)^7 ≤ h → h ≤ (i+1)^19 →
            CutApproximation e S (k n) (k n) P (towerSide i h (j+1)) (t n)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}

theorem TowerCellCutApproximation.plain (a : TowerCellCutApproximation A e S) :
    CellCutApproximation A e S := by
  intro k j hk c t hc ht
  obtain ⟨T,_,hT⟩ := a (fun _ => k) j (TowerBound.const k) (fun _ => hk)
    (fun _ => c) (fun _ => t) (fun _ => hc) (fun _ => ht)
    (RealTowerBound.const c⁻¹) (RealTowerBound.const t⁻¹)
  filter_upwards [eventually_ge_atTop (T 0)] with i hi
  exact hT 0 i hi j le_rfl

end SarnakK.PrimeTransfer
