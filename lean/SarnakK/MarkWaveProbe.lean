module

public import SarnakK.MarkWaveRange

/-!
# Detection of a row class independent of its presentation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def RangeProbeOn (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (Φ : Finset Letter → ℕ → Prop) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ U : ℕ → Finset Letter, ∃ v t : ℕ → ℕ, ∃ τ : ℕ → ℝ,
      TowerBound v ∧ TowerBound t ∧ (∀ n, 0 < τ n) ∧ RealTowerBound (fun n => (τ n)⁻¹) ∧
      (∀ n, ∀ b ∈ U n, SmallLetter b (v n)) ∧ (∀ n, ∃ w ≤ v n, Φ (U n) w) ∧
      ∀ n i : ℕ, t n ≤ i → ∀ k : ℕ, 2*dK ≤ k → k ≤ u n →
        ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ},
          A.Cell i ξ (u n : ℝ)⁻¹ P → SideRange i h →
          DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
            (latticeProbes e (U n) (2^i*h)) (u n:ℝ)⁻¹ (τ n) (ratio K i) (C*u n)

theorem lattice_range_probe {A : BallSupply K} {e : Coordinates K} {T : Finset Letter}
    {Φ : Finset Letter → ℕ → Prop} :
    RangeProbeOn A e (latticeWaves e T) Φ ↔ RangeProbeWhere A e T Φ := Iff.rfl

end SarnakK.PrimeTransfer.MarkWave
