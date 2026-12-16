module

public import SarnakK.SignBridgeLiftLoss

/-!
# Single-stage hypotheses for the simultaneous lift
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

def finalLoss (σ t₀ t ε μ : ℝ) :=
  μ + 2 * weakLoss t μ ((μ + (2 * μ + ε * σ) / t₀) / t₀ + (2 * μ + ε * σ) / t₀) 4

/-- A single choice of the cover and transport parameters works for all graphs
and all systems of marked colours satisfying the structural hypotheses. -/
structure Fee (N W k J b d : ℕ) (σ t₀ t β C ε δ : ℝ) where
  r : ℕ
  m : ℕ
  j : ℕ
  α : ℝ
  u : ℝ
  v : ℝ
  η : ℝ
  μ : ℝ
  primes : 0 < (N:ℝ)
  classes : 0 < J
  cap : 0 ≤ C
  error : 0 ≤ ε
  seeds : 0 ≤ σ
  left : 0 < t₀
  degree : 0 < t
  absorb : 2*C*σ + ε ≤ t₀
  cut : k ≤ r
  cover : 2*(N*W)*k ≤ r^2
  mult : 2*(N*W)^2 ≤ m*r^2
  overlap : 2*(m*k) ≤ r
  loss : LossBounds N W k m r j b d α
  nonneg : 0 ≤ α
  density : W*J*σ ≤ t₀^3/32
  diagonal : (d:ℝ) ≤ t₀^3/32*N
  positive : 0 < η
  budget : 0 < μ
  gap : σ + (6*α+132*u)/η + (6*α+132*v)/μ < t₀^3/16-α
  strong : 4*η < β
  weak : finalLoss σ t₀ t ε μ ≤ δ
  upos : 0 ≤ u
  ule : u ≤ 1
  vpos : 0 ≤ v
  vle : v ≤ 1
  pair : 2*k ≤ j
  large : (j:ℝ) ≤ (2*u)*r
  small : (j:ℝ) ≤ (2*v)*r
  store : (r:ℝ) ≤ σ*N*u^4*v^7
  marked : 2*((b+1)*(d*W)) < r

def Toll (N W k J b d : ℕ) (σ t₀ t β C ε δ : ℝ) : Prop :=
  Nonempty (Fee N W k J b d σ t₀ t β C ε δ)

end SarnakK.SimLift
