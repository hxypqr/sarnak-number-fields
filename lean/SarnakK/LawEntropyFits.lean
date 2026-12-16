module

public import SarnakK.LawEntropyPlan
public import SarnakK.RowBridgeResidues

/-!
# Numerical input to the induction on balanced row windows

The initial data use cap M, rate exponent g and lattice radius L₀.
The geometry constant c is uniform over every choice of prime cells.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid.Chain
open NumberField Hecke EntropyScale
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

local notation "dK" => Module.finrank ℚ K

structure Fits (B : Chain P G u) (M g c L₀ : ℝ) : Prop where
  thin : ∀ j < depth u, ∑ s, ((B.layer j).v s)⁻¹ ≤ 1/12
  mesh : meshSize dK c u ≤ L
  width : 8 * (c+3) ≤ L₀ / 2 * (theta dK u - 1)
  range_lo : ∀ j < depth u, ∀ b, B.lo (j+1) ≤ B.lo j * (B.layer j).spanSize b
  range_hi : ∀ j < depth u, ∀ b, B.hi j * (B.layer j).spanSize b ≤ B.hi (j+1)
  charge : ∀ j < depth u, ∀ b,
    B.bill j + residueFactor K * (B.layer j).spanSize b ≤ B.bill (j+1)
  period : ∀ j < depth u, ∀ b, B.bill j ≤ (B.layer j).spanSize b
  separate : ∀ j < depth u, ∀ s t,
    c * (B.hi j * (2 * L₀+1)^dK) < (B.layer j).x s t
  price : ∀ j < depth u, 8 * (B.plan M g).D j * B.price j ≤
    Real.exp ((B.plan M g).g j / 10)
  rate : ∀ j < depth u, residueFactor K * (B.plan M g).cap j *
    Real.exp (3*(B.plan M g).g j/2) ≤ B.lo j * L₀^dK

end SarnakK.OrdinaryLaw.EntropyGrid.Chain
