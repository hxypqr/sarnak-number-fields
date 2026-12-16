module

public import SarnakK.LawEntropyRowCost

/-!
# Changing the period of an old weight in a row bill

An alignment modulus can vary with the suffix. If two residue weights
agree on every integral representative, they give the same transferred
cost. This permits using the fixed earlier period for the CRT estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

variable {K J : Type} [Field K] [NumberField K] [Fintype J]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {ρ : Measure (TimedOrbit K)} [IsFiniteMeasure ρ]
    {q r : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hr : r ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (Z : (𝓞 K ⧸ r) → ℝ)
    (hw : ∀ x, W (Ideal.Quotient.mk q x) = Z (Ideal.Quotient.mk r x))

include hw in
theorem TimedSamples.weight_coherent (h : TimedSamples e Ω R l ρ) :
    ∀ᵐ y ∂unitMass ρ, ∀ x : 𝓞 K,
      W (readIdeal e q hq y.2 + Ideal.Quotient.mk q x) =
      Z (readIdeal e r hr y.2 + Ideal.Quotient.mk r x) := by
  have hm : q ⊓ r ≠ ⊥ := fun he => mul_ne_zero hq hr
    (bot_unique (Ideal.mul_le_inf.trans he.le))
  apply unitMass_ae
  filter_upwards [h.readIdeal_factor hm hq inf_le_left,h.readIdeal_factor hm hr inf_le_right]
    with y hy hz x
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (readIdeal e _ hm y.2)
  rw [← hy,← hz,← hb,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk,← map_add,
    ← map_add,hw]

variable (u : J → 𝓞 K) (g : TimedOrbit K → J → ℝ)

include hw in
theorem TimedSamples.wordError_lift (h : TimedSamples e Ω R l ρ) :
    wordError e ρ q hq W u g = wordError e ρ r hr Z u g := by
  refine integral_congr_ae ?_
  filter_upwards [h.weight_coherent hq hr W Z hw] with y hy
  exact Finset.expect_congr rfl fun i _ => congrArg (· * _) (hy (u i))

include hw in
theorem TimedSamples.extraError_lift (h : TimedSamples e Ω R l ρ)
    {L : Type} (p : L → Ideal (𝓞 K)) (hn : ∀ i, p i ≠ ⊥)
    (F : (∀ i, 𝓞 K ⧸ p i) → ℝ) :
    extraError e ρ hq p hn W F u g = extraError e ρ hr p hn Z F u g := by
  refine integral_congr_ae ?_
  filter_upwards [h.weight_coherent hq hr W Z hw] with y hy
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [hy]

include hw in
theorem TimedSamples.rowWordCost_lift (h : TimedSamples e Ω R l ρ)
    {S T : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)] [Fintype T]
    (p : (Σ s, I s) → Ideal (𝓞 K)) (P : T → Ideal (𝓞 K))
    [∀ i, Fintype (𝓞 K ⧸ p i)] [∀ i, Fintype (𝓞 K ⧸ P i)]
    (hn : ∀ l, p l ≠ ⊥) (hN : ∀ i, P i ≠ ⊥) (η upper : ℝ) :
    rowWordCost e ρ hq p P hn hN W u g η upper =
      rowWordCost e ρ hr p P hn hN Z u g η upper := by
  simp only [rowWordCost,h.extraError_lift hq hr W Z hw u g]

end SarnakK.OrdinaryLaw
