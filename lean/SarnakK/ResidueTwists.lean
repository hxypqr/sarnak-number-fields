module

public import SarnakK.NonunitCost
public import SarnakK.QuotientCharacter
public import SarnakK.TwistSeparation

/-!
# Applying prime-element estimates to all orbit quotients

The analytic input uses multiplicative characters of the full residue
ring extended by zero on nonunits. The smoothing condition is stated
for the original complex phases before twisting.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory SarnakK.ColourMatrix
open scoped NumberField BigOperators Classical ComplexConjugate

private theorem residue_norm {G : Type} [CommGroup G] [Fintype G] (ψ : DualLabels G) (g : G) :
    ‖ψ (Additive.ofMul g)‖ = 1 := ψ.norm_apply (Additive.ofMul g)

variable {K Ω I : Type} [Field K] [NumberField K] [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {A P : Finset (𝓞 K)}
    {E : Finset ((↥A × ↥P) × (↥A × ↥P))} {Y N C W e : ℝ} {b : ℕ}

theorem residue_twists (hb : 0 < b) (D : EdgeData μ I E Y N C W e)
    (l : I → 𝓞 K) (hembed : ∀ p : ↥P, l (D.embed p) = p.val)
    (hprime : ∀ p, Prime (Ideal.span {l p}))
    (hinj : Function.Injective (fun p => Ideal.span ({l p} : Set (𝓞 K))))
    {L δ : ℝ} (hL : 0 ≤ L)
    (hw : Integrable D.w μ) (hχ : ∀ p, Measurable (fun ξ => D.χ ξ p))
    (hbound : ∀ ξ p, ‖D.χ ξ p‖ ≤ L)
    (ho : ∀ x y, x ≠ y → (∫ ξ, (D.b ξ : ℂ) * (D.z ξ x * conj (D.z ξ y)) ∂μ) = 0)
    (hcost : δ + (b.primeFactors.card : ℝ) * Module.finrank ℚ K * L ≤ e)
    (hchar : ∀ χ : MulChar (labelRing K b) ℂ, ∀ ξ,
      ‖∑ i, D.χ ξ i * χ (reduceLabel K b (l i))‖ ≤ (if χ = 1 then D.main ξ else 0) + δ) :
    ∀ H : Subgroup (labelRing K b)ˣ, ∃ g : I → (labelRing K b)ˣ ⧸ H,
      (∀ p : ↥P, g (D.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
      ∀ a : ↥A → (labelRing K b)ˣ ⧸ H, TwistInput D a g := by
  intro H
  have : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype ((labelRing K b)ˣ ⧸ H) := Fintype.ofFinite _
  let g := fun p => QuotientGroup.mk' H (labelUnit b (l p))
  refine ⟨g,fun p => by simp only [g,hembed],?_⟩
  intro a
  refine twistInput_of_bounds D a g hw hχ hbound ho ?_
  intro ψ ξ
  let v := fun p => ψ (Additive.ofMul (g p)⁻¹)
  have hv (p : I) : ‖v p‖ = 1 := residue_norm ψ ((g p)⁻¹)
  have he (p : I) (hp : IsUnit (reduceLabel K b (l p))) :
      quotientCharacter H ψ (reduceLabel K b (l p)) = v p := by
    have h := quotientCharacter_unit H ψ (labelUnit b (l p))
    have hu : (labelUnit b (l p)).val = reduceLabel K b (l p) := by
      rw [labelUnit,dite_eq_left hp]
      exact hp.unit_spec
    rw [hu] at h
    exact h
  have h₁ := zero_extension_cost l hprime hinj hb (quotientCharacter H ψ)
    (D.χ ξ) hL (hbound ξ) v hv he
  have h₂ := hchar (quotientCharacter H ψ) ξ
  have hmain : (if quotientCharacter H ψ = 1 then D.main ξ else 0) =
      principalPart D.main ψ ξ := by
    by_cases h : ψ = 0 <;> simp [quotientCharacter_eq_one_iff, principalPart, h]
  rw [hmain] at h₂
  refine h₁.trans ?_
  linarith only [h₂,hcost]

end SarnakK.Frequency
