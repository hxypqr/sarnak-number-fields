module

public import SarnakK.RowSignKai

/-!
# A linear-forms input with explicit coordinates, heights and local densities
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

/-- A local factor written as an ordinary unit-test probability.
An arbitrary finite set of representatives for the input lattice
modulo p may be used, with surjectivity and its fibres checked. -/
def FormDensities (s : Finset J) (b : J → 𝓞 K) (L : J → E →ₗ[𝓞 K] 𝓞 K)
    (β : ℕ → ℝ) : Prop :=
  (∀ p, ¬ p.Prime → β p = 1) ∧ ∀ p : ℕ, p.Prime →
    ∃ Z : Type, ∃ _ : Fintype Z, ∃ r : E → Z,
      Function.Surjective r ∧
      (∀ x y, r x = r y ↔ ∃ z : E, x = y + (p : 𝓞 K) • z) ∧
      ∃ φ : J → Z → ModRing K p,
        (∀ j ∈ s, ∀ x, φ j (r x) = reduceMod K p (b j + L j x)) ∧
        β p = ((p:ℝ)^dK / (Nat.card (ModRing K p)ˣ:ℝ)) ^ s.card *
          𝔼 z : Z, if ∀ j ∈ s, IsUnit (φ j z) then (1:ℝ) else 0

/-- Supremum norm of each coefficient vector, with the constant
term divided by the ambient side. -/
def FormHeight (e : Coordinates K) (f : E ≃+ (I → ℤ))
    (N : ℕ) (H : ℝ) (b : 𝓞 K) (L : E →ₗ[𝓞 K] 𝓞 K) : Prop :=
  (∀ j, |(e b j:ℝ)| / N ≤ H) ∧
  ∀ i : I, ∀ j, |(e (L (f.symm (Pi.single i 1))) j:ℝ)| ≤ H

/-- Specialization of Wataru Kai, Linear patterns of prime elements
in number fields, arXiv:2306.16983, Theorem 12.1 and Remark 12.2.
The target ideal is the ring of integers with its chosen integral basis.
We restrict to linear parts over the ring of integers, use a natural
saving exponent, and take the maximum error constant over the finitely
many allowed dimensions and numbers of forms. The domains and
coefficients may still vary with N. -/
def KaiLinear (e : Coordinates K) : Prop :=
  ∀ A : ℕ, 2 ≤ A → ∀ d t : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (E : Type) [AddCommGroup E] [Module (𝓞 K) E]
      (I J : Type) [Fintype I] (f : E ≃+ (I → ℤ)),
    2 ≤ Fintype.card I → Fintype.card I ≤ d →
    ∀ s : Finset J, 2 ≤ s.card → s.card ≤ t →
    ∀ (b : J → 𝓞 K) (L : J → E →ₗ[𝓞 K] 𝓞 K),
      (∀ j ∈ s, FormHeight e f N (Real.log N ^ A) (b j) (L j)) →
      (∀ j ∈ s, ∀ k ∈ s, j ≠ k →
        Finite (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k))))) →
    ∀ β : ℕ → ℝ, FormDensities s b L β →
    ∀ Ω : Set (I → ℝ), Convex ℝ Ω → MeasurableSet Ω → (∀ y ∈ Ω, ∀ i, |y i| ≤ N) →
    ∀ D : Finset E, (∀ x, x ∈ D ↔ (fun i => (f x i:ℝ)) ∈ Ω) →
      |((∑ x ∈ D, ∏ j ∈ s, principalMangoldt (b j + L j x)) -
        volume.real Ω * ((dedekindZeta_residue K)⁻¹ ^ s.card * (∏' p, β p))) /
          (N:ℝ) ^ Fintype.card I| ≤ C / Real.log N ^ A

end SarnakK.PrimeClasses
