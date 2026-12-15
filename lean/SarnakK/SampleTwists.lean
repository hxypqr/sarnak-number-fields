module

public import SarnakK.PrimeSamples
public import SarnakK.ResidueTwists

/-!
# From weighted prime elements to the orbit quotient tests

A finite sample matching a weight on the mixed embedding can be
tested with the two prime sum estimates. In the principal case the
lower cutoff deletes the modulus. The cost of extending a quotient
character by zero is still charged by the orbit argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory NumberField SarnakK.ColourMatrix SarnakK.Hecke
open scoped BigOperators Classical ComplexConjugate

variable {K Ω I : Type} [Field K] [NumberField K] [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {A P : Finset (𝓞 K)}
    {E : Finset ((↥A × ↥P) × (↥A × ↥P))} {Y N C W e : ℝ} {b : ℕ}

theorem residue_twists_of_weights (hb : 0 < b) (D : EdgeData μ I E Y N C W e)
    (l : I → 𝓞 K) (hembed : ∀ p : ↥P, l (D.embed p) = p.val)
    (hprime : ∀ p, Prime (Ideal.span {l p}))
    (hinj : Function.Injective (fun p => Ideal.span ({l p} : Set (𝓞 K))))
    {L δ : ℝ} (hL : 0 ≤ L)
    (hw : Integrable D.w μ) (hχ : ∀ p, Measurable (fun ξ => D.χ ξ p))
    (hbound : ∀ ξ p, ‖D.χ ξ p‖ ≤ L)
    (ho : ∀ x y, x ≠ y → (∫ ξ, (D.b ξ : ℂ) * (D.z ξ x * conj (D.z ξ y)) ∂μ) = 0)
    (hcost : δ + (b.primeFactors.card : ℝ) * Module.finrank ℚ K * L ≤ e)
    {Q r : ℝ} (hQ : 0 < Q) (hcut : (b : ℝ) ^ Module.finrank ℚ K < r * Q ^ Module.finrank ℚ K)
    (F : Ω → C(mixedEmbedding.mixedSpace K, ℂ))
    (hs : ∀ ξ z, F ξ z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (hoff : ∀ ξ, ∀ p : PrimeElement K, p.val ∉ Set.range l → F ξ (Q⁻¹ • arch K p.val) = 0)
    (ha : ∀ ξ i, D.χ ξ i =
      (Real.log (Ideal.absNorm (Ideal.span {l i}) : ℝ) : ℂ) * F ξ (Q⁻¹ • arch K (l i)))
    (m : Ω → ℂ) (hm : ∀ ξ, ‖m ξ‖ ≤ D.main ξ)
    (hmain : ∀ ξ, ‖(∑' p : PrimeElement K,
      (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) *
        F ξ (Q⁻¹ • arch K p.val)) - m ξ‖ ≤ δ)
    (htwist : ∀ η : MulChar (labelRing K b) ℂ, η ≠ 1 →
      ∀ ξ, ‖∑' p, primeWeight η (F ξ) Q p‖ ≤ δ) :
    ∀ H : Subgroup (labelRing K b)ˣ, ∃ g : I → (labelRing K b)ˣ ⧸ H,
      (∀ p : ↥P, g (D.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
      ∀ a : ↥A → (labelRing K b)ˣ ⧸ H, TwistInput D a g := by
  apply residue_twists hb D l hembed hprime hinj hL hw hχ hbound ho hcost
  intro η ξ
  rw [prime_samples η (F ξ) Q l (D.χ ξ) hprime hinj (hoff ξ) (ha ξ)]
  by_cases he : η = 1
  · rw [ite_eq_left he,he]
    simp_rw [primeWeight_one (F ξ) hQ hb hcut (hs ξ)]
    have ht := add_le_add (hmain ξ) (hm ξ)
    rw [add_comm δ] at ht
    simpa only [sub_add_cancel] using (norm_add_le _ _).trans ht
  · rw [ite_eq_right he,zero_add]
    exact htwist η he ξ

end SarnakK.Frequency
