module

public import SarnakK.RowBridgePrimeFit

/-!
# Data supplied by the two-stage row fit

The upper record is read together with the public residue. On a hit
it recovers the corresponding row exactly. The costs of the envelope
and of the comparison to the prediction remain separate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

structure PrefixFitData (e : Coordinates K) (ν : Measure (TimedOrbit K))
    (T : Finset (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    {V : Type} [Fintype V] (v : V → 𝓞 K)
    {q : Ideal (𝓞 K)} (W : (𝓞 K ⧸ q) → ℝ)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (J : Type) (δ ε : ℝ) where
  A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ
  pick : TimedOrbit K → J
  F : TimedOrbit K → V → ↥T → ℝ
  envelope : ∀ b, HasEnvelope (principalRow T) v (publicWeights q v W b) (A b) readWord δ
  integrable : Integrable (timedBill e hq (principalRow T) hn v
    (publicWeights q v W) F (shiftedTarget e v (predictionWord ν))) ν
  price : (∫ y, timedBill e hq (principalRow T) hn v
    (publicWeights q v W) F (shiftedTarget e v (predictionWord ν)) y ∂ν) ≤ ν.real Set.univ * ε
  hit : ∀ᵐ y ∂ν, ∀ x i, timedMarks e (principalRow T) hn v y x i ≠ 0 →
    A (readIdeal e q hq y.2) (pick y) x i = F y x i
  meas : ∀ j, MeasurableSet {y | pick y = j}
  bound : ∀ b j x i, |A b j x i| ≤ 1

end SarnakK.OrdinaryLaw
