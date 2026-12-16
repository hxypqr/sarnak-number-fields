module

public import SarnakK.RaisingBridgeLocalWindows

/-!
# A test with small oscillation away from an exceptional layer
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

structure MovingTest (Z : 𝓞 K → ℂ) (L X H C D ρ : ℝ) : Prop where
  support : ∀ n ∉ annulus K (2*L) X, Z n = 0
  unit : ∀ n, ‖Z n‖ ≤ C
  osc : ∃ E : Finset (𝓞 K), (E.card:ℝ) ≤ C*(ρ+H⁻¹)*X^dK ∧
    ∀ n ∉ E, ∀ y, ‖arch K y - arch K n‖ ≤ ρ*H → ‖Z y - Z n‖ ≤ C*D*ρ

/-- Only the oscillation of the factors inside their own windows matters. -/
structure WindowFactor {ι : Type} (I : ι → Set (𝓞 K)) (g : ι → 𝓞 K → ℂ)
    (H D ρ : ℝ) : Prop where
  unit : ∀ i, ∀ n ∈ I i, ‖g i n‖ ≤ 1
  osc : ∀ i, ∀ n ∈ I i, ∀ y ∈ I i, ‖arch K y - arch K n‖ ≤ ρ*H →
    ‖g i y - g i n‖ ≤ D*ρ

end SarnakK.PrimeTransfer
