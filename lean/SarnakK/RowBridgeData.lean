module

public import SarnakK.RowBridgeEnvelopeCost
public import SarnakK.PrefixBridgeData

/-!
# Turning the stored hypothetical rows into the prefix observation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [NumberField K] [Fintype V] [Fintype J] [Nonempty J]
    {e : Coordinates K} {μ : Measure (TimedOrbit K)}
    {q : Ideal (𝓞 K)} {T : Finset (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]

set_option maxHeartbeats 1500000 in
theorem prefix_data_of_fitted_sample (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥)
    (hN : ∀ i, principalRow T i ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K)
    (C : (∀ s, I s) → J → V → ℝ) (F : ↥T → J → V → ℝ)
    (E : Finset (V → ℝ)) (A : TimedOrbit K → V → ℝ) (hm : ∀ y, A y ∈ E)
    (hA : Measurable A) (hF : ∀ i j x, |F i j x| ≤ 1) {δ ε : ℝ}
    (he : UniformEnvelope (principalRow T) v W (RowCode p E) δ)
    (hb :
      let L := timedBill e hq (principalRow T) hN v (publicWeights q v W)
        (fittedSample p (principalRow T) W v C F E A hm e hq hn hN)
        (shiftedTarget e v (predictionWord μ))
      Integrable L μ ∧ (∫ y, L y ∂μ) ≤ μ.real Set.univ * ε) :
    Nonempty (PrefixFitData e μ T v W hq hN (RowCode p E) δ ε) := by
  have hbound := storedRows_bound p (principalRow T) W v C F E hF
  exact ⟨{
    A := storedRows p (principalRow T) W v C F E
    pick := rowCode e p hn E A hm
    F := fittedSample p (principalRow T) W v C F E A hm e hq hn hN
    envelope := he _ hbound
    integrable := hb.1
    price := hb.2
    hit := Eventually.of_forall (storedRows_hit p (principalRow T) hq hn hN W v C F E A hm)
    meas := rowCode_atoms p hn E A hm hA
    bound := hbound
  }⟩

end SarnakK.OrdinaryLaw
