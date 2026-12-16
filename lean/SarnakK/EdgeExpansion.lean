module

public import SarnakK.EdgeTestData

/-!
# Spectral domination and quotient expansion from a single joint test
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

variable {R μ}

open SimLift

theorem TestBounds.spread (h : R.TestBounds μ U Q s M D L ε e)
    (hp : TestPositions s U Q E Y)
    {t : ℝ} (hY : 0 < Y) (hP : 0 < (P.card:ℝ)) (ht : 0 < t)
    (hsmall : 2*((1/Y)*(2*e^2)*(A*(r⁻¹)^dK)) ≤ t/4) :
    QuotientSpread E t D (8*(∑' ξ, 2*M ξ^2)/Y/t) := by
  let : MeasurableSpace (R.Torus →ₜ* Circle) := ⊤
  let : DiscreteMeasurableSpace (R.Torus →ₜ* Circle) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  apply quotientSpread_of_edges hY hP ht hsmall (h.cover hp).data
  intro b hb hD
  refine edge_residue R μ hb (h.cover hp) (fun i => i.val) (fun _ => rfl)
    (fun i => (U.bounds _ _ i.property).1) ?_ h.nonneg
    (fun i => (h.atom _ i.property).2) (h.cost b hb hD) (h.test hb hD)
  exact fun p q he => Subtype.ext (U.inj _ p.property q.property he)

theorem TestBounds.comparison (h : R.TestBounds μ U Q s M D L ε e)
    (hp : TestPositions s U Q E Y) (hY : 0 < Y) :
    ∃ F : 𝓞 K → 𝓞 K → ℝ, (∀ x ∈ Z, ∀ y ∈ Z, Y / (P.card:ℝ)^2 *
      (Overlap.edgeCount E (fun a => a.1.val) x y : ℝ) ≤ (∑' ξ, 2*M ξ^2) + F x y) ∧
      (∀ f : ↥Z → ℝ, |(1/Y) * ∑ x, f x * RobustSet.step (1/Y)
        (fun i j : ↥Z => F i.val j.val) f x| ≤
          (1/Y)*(2*e^2)*(A*(r⁻¹)^dK)*((1/Y) * ∑ x, f x ^ 2)) := by
  let : MeasurableSpace (R.Torus →ₜ* Circle) := ⊤
  let : DiscreteMeasurableSpace (R.Torus →ₜ* Circle) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact edge_comparison hY (h.cover hp).data

end SarnakK.PrimeTransfer.ArchPeriod
