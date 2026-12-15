module

public import SarnakK.Field
public import SarnakK.Local

/-!
# Arithmetic interfaces

The two propositions below are open obligations in this development.
The first is the Gowers part of the short-box theorem on the required
annuli. The second is the forward part of the local-to-Chowla theorem
at a single order. No theorem here assumes an unnamed oracle.
-/

@[expose] public section

namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The analytic estimate needed from the short-box argument. -/
def ShortBoxTarget (K : Type) [Field K] [NumberField K] : Prop :=
  Hecke.Hypothesis K → ∀ e : Coordinates K, ShortBoxInput e

/-- Recovery and prime replacement at fixed order r, for up to r+1 forms.
The input is the literal iterated limit, with all the archimedean cutoffs. -/
def RecoveryTarget (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (e : Coordinates K) (r : ℕ), 2 ≤ r →
    (∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0)) →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
      volume (frontier Ω) = 0 →
    ∀ {ι : Type} (s : Finset ι), s.Nonempty → s.card ≤ r + 1 →
      ∀ (a b : ι → 𝓞 K), (∀ i ∈ s, a i ≠ 0) →
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
      ∀ c : 𝓞 K → ℂ, PeriodicWeight c → ∀ w : ι → Weight,
        Tendsto (fun R : ℝ =>
          (∑ n ∈ region e Ω R, c n * ((∏ i ∈ s, weight (w i) (a i * n + b i) : ℝ) : ℂ)) /
            ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0)

theorem ordinary_of_local (hrec : RecoveryTarget K) {e : Coordinates K}
    (h : LocalUniformity e) : OrdinaryChowla e := by
  intro Ω hΩ hb ι s hs
  let r := max 2 (s.card - 1)
  have hr : 2 ≤ r := le_max_left _ _
  have hk : s.card ≤ r + 1 := by unfold r; omega
  exact hrec e r hr (h.iterated_limit r hr) Ω hΩ hb s hs hk

theorem theorem12_of_inputs (hshort : ShortBoxTarget K) (hrec : RecoveryTarget K) :
    Theorem12 K :=
  fun hK e => ordinary_of_local hrec (localUniformity_of_shortBoxInput (hshort hK e))

theorem theorem11_of_inputs (hshort : ShortBoxTarget K) (hrec : RecoveryTarget K) :
    Theorem11 K :=
  theorem11_of_theorem12 (theorem12_of_inputs hshort hrec)

end SarnakK
