module

public import SarnakK.HeckeBridgeRealBounds
public import SarnakK.BallEnclosure
public import SarnakK.PrimeModel
public import SarnakK.RowSignComplex

/-!
# Short prime patterns with controlled parameters
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke NumberField
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def ShortPatterns (e : Coordinates K) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ C : ℝ, 1 ≤ C →
    ∀ R : ℕ → ℕ, TowerBound R → (∀ n, 0 < R n) →
    ∀ ε : ℕ → ℝ, RealTowerBound (fun n => (ε n)⁻¹) → (∀ n, 0 < ε n) →
    ∃ T : ℕ → ℕ, ∃ H : ℕ → ℝ, TowerBound T ∧ RealTowerBound H ∧ (∀ n, 0 < H n) ∧
    ∀ n i : ℕ, T n ≤ i →
    ∀ c : Finset (Fin s) → ℤ, Function.Injective c → c ∅ = 0 → (∀ ω, (c ω).natAbs ≤ R n) →
    ∀ f : 𝓞 K → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ x, x ∉ cube e (R n * 2^i) → f x = 0) →
    ‖∑ α ∈ centredBox e (C*((2^i:ℕ):ℝ)), (principalMangoldt α:ℂ) *
      ∑ x ∈ cube e (R n * 2^i), ∏ ω : Finset (Fin s), vertexConj ω.card (f (x + c ω • α))‖ ≤
      (ε n + H n * complexBoxUniformity (cube e (R n * 2^i)) (2^s) f ^ (2^(2^s):ℕ)) *
        ((2^i:ℕ):ℝ)^dK * ((R n * 2^i:ℕ):ℝ)^dK

end SarnakK.PrimeTransfer.MarkWave
