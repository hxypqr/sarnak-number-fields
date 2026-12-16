module

public import SarnakK.EdgeScreen
public import SarnakK.PrincipalModes
public import SarnakK.CharBridgeCharacters
public import SarnakK.RowSignNetwork

/-!
# From smooth sums to one set of simultaneous quotient estimates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open ColourMatrix
variable {I : Type} [Fintype I] {Z P : Finset (𝓞 K)}
    {E : Finset ((↥Z × ↥P) × (↥Z × ↥P))}
    {r A Y N C W e : ℝ}

variable {U : BallSupply K} {Q : ℕ} {D ε L : ℝ}
  {s : R.Smear μ r A} {M : (R.Torus →ₜ* Circle) → ℝ}

structure TestBounds (U : BallSupply K) (Q : ℕ) (s : R.Smear μ r A)
    (M : (R.Torus →ₜ* Circle) → ℝ) (D L ε e : ℝ) : Prop where
  one : 1 ≤ D
  loss : ε ≤ e
  sum : Summable (fun ξ => 2*M ξ^2)
  nonneg : 0 ≤ L
  atom : ∀ p ∈ U.T Q, edgeAtom U Q p ∈ Set.Icc 0 L
  cost : ∀ b : ℕ, 0 < b → (b:ℝ) ≤ D →
    ε + (b.primeFactors.card:ℝ)*dK*L ≤ e
  test : ∀ {b : ℕ}, 0 < b → (b:ℝ) ≤ D → ∀ η : MulChar (labelRing K b) ℂ,
    ∀ ξ : R.Torus →ₜ* Circle,
    ‖∑ p : ↥(U.T Q), amp μ s.k (fun i : ↥(U.T Q) => R.point i.val)
        (fun i => edgeAtom U Q i.val) ξ p * η (reduceLabel K b p.val)‖ ≤
      (if η = 1 then M ξ else 0) + ε

variable {R μ}

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem TestBounds.principal (h : R.TestBounds μ U Q s M D L ε e)
    (ξ : R.Torus →ₜ* Circle) :
    ‖∑ p : ↥(U.T Q), amp μ s.k (fun i : ↥(U.T Q) => R.point i.val)
        (fun i => edgeAtom U Q i.val) ξ p‖ ≤ M ξ + e := by
  have h₁ := h.test (b:=1) (by decide) (by simpa using h.one) 1 ξ
  simp only [MulChar.one_apply (one_residue_unit _),mul_one,ite_true] at h₁
  exact h₁.trans (add_le_add le_rfl h.loss)

structure TestPositions (s : R.Smear μ r A) (U : BallSupply K) (Q : ℕ)
    (E : SimLift.Arcs Z P) (Y : ℝ) : Prop where
  sub : P ⊆ U.T Q
  apart : ∀ x y : ↥Z, x ≠ y → autocorr μ s.k (R.point x.val) (R.point y.val) = 0
  edge : ∀ x y : ↥Z, ∀ p q : ↥P, ((x,q),(y,p)) ∈ E →
    Y / (P.card:ℝ)^2 ≤ autocorr μ (blend μ s.k s.k)
      (R.point x.val * R.point p.val) (R.point y.val * R.point q.val) *
      (edgeAtom U Q p.val * edgeAtom U Q q.val)

def TestBounds.cover (h : R.TestBounds μ U Q s M D L ε e)
    (hp : TestPositions s U Q E Y) :
    FourierCover μ ↥(U.T Q) E Y P.card (∑' ξ, 2*M ξ^2) (A*(r⁻¹)^dK) e where
  sep := R.separates
  embed := ⟨fun p => ⟨p.val,hp.sub p.property⟩,fun _ _ he => Subtype.ext (congrArg (fun q : ↥(U.T Q) => q.val) he)⟩
  X x := R.point x.val
  P i := R.point i.val
  a i := edgeAtom U Q i.val
  k := s.k
  v := s.k
  hk := s.one
  hv := s.one
  main := M
  prime := h.principal
  bound := h.sum
  total := le_rfl
  energy := s.energy
  nonneg p := (h.atom _ p.property).1
  separated := hp.apart
  cover := hp.edge

end SarnakK.PrimeTransfer.ArchPeriod
