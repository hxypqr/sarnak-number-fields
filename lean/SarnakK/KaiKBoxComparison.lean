module

public import SarnakK.KaiKBoxPull
public import SarnakK.MixedKRaw

/-!
# A two-step comparison before restoring the affine cube parameter
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open SimLift MarkWave.Lifting MixedCentral TwoStep

/-- Positive coordinates on the step-d subcube whose first sample is m. -/
def cubeParameter (e : Coordinates K) (m : G) (d : ℕ) (t : V) :=
  rawTime e (m - d*firstPoint e) + (d:ℝ) • t

/-- The left error need only be bounded on the indicated ball in cube
coordinates. The right factor is integral after the anisotropic dilation N. -/
def CubeComparison (e : Coordinates K) {r : ℕ} (L : SkewLaw r)
    (g k : V → (Fin r → ℝ) × ℝ) (p q m : G) (d l D s N : ℕ) (B : ℝ) : Prop :=
  ∃ ε γ : V → (Fin r → ℝ) × ℝ,
    Compares L.B (fun t => g (timeMul e p (cubeParameter e m d t)))
      (fun t => k (timeMul e q (cubeParameter e m d t))) ε γ ∧
    Small (Metric.closedBall (0 : V) ((D:ℝ)^13*l)) B ε ∧
    IntegralPair s (amplify N ∘ γ)

end SarnakK.PrimeTransfer.MarkGraph
