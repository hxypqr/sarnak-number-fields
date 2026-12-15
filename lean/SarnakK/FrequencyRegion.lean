module

public import SarnakK.PrimeRegion
public import SarnakK.ChooseCutoff
public import SarnakK.EdgeComparison

/-!
# Prime sums to the four-layer region

The scalar harmonic-analysis inputs include the majorant at each
labelled displacement, orthogonality at distinct centres and the
pointwise prime sum bound. The operator comparison is a conclusion.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open SarnakK.RobustSet MeasureTheory
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K] {A P : Finset (𝓞 K)}
    {X : Type} [Fintype X] (v : ↥A × ↥P → X → ℂ)

/-- The spectral error and the spectral cutoff are derived from the
smoothing and prime-sum data before the graph is pruned. -/
theorem frequency_region (m : X → 𝓞 K) {Q h r : ℝ} {H : ℕ}
    (hr : 0 < r) (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {τ M ρ E d : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M)
    (hρ : 0 ≤ ρ) (hrow : ∀ i, ρ ≤ ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖)
    (herr : (∑ e ∈ active v, ‖weighted v ν e - plain v e‖) ≤ E)
    {Y L C W η σ : ℝ} (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card : ℝ))
    (hcap : (A.card : ℝ) ≤ L) (hc : 0 < C) (hd : 0 < d) (hσ : 0 < σ) (hW : 0 ≤ W)
    (hsmall : (1 / Y) * (2 * η ^ 2) * W ≤ errorLimit (L / Y * C) d σ)
    (hbudget : (∑ x, ν x) * (E + ((A.card : ℝ) * P.card * Module.finrank ℚ K) * M +
      ((A.card : ℝ) * P.card * P.card) * τ + (2 * (d * (P.card : ℝ) ^ 2) * A.card) * M) <
        ((A.card : ℝ) * ρ) ^ 2)
    {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    (D : Frequency.EdgeData μ I (primeEdges v τ) Y P.card C W η) :
    ∃ S ⊆ A, S.Nonempty ∧ ∃ U W : Finset ↥S, ∃ Z : ℕ → Finset ↥S,
      LiftRegion (1 / L) σ (firstDegree (L / Y * C) d) (layerDegree (L / Y * C) d σ)
        (3 / 4 * seedFloor (L / Y * C) d σ)
        (onSet (labelKernel (primeEdges v τ) (fun b => b.1.val) S L P.card) (Z 4)) U W Z := by
  obtain ⟨F,hdom,hF⟩ := Frequency.edge_comparison hY D
  have hb := choose_cutoff (show 0 < L / Y * C by positivity) hd hσ (by positivity) hsmall
  exact prime_region v m hr hgap hsep hprime hinj hp hl hs ν u hν hu hτ hM hbound hρ hrow
    herr hY hL hN hcap hb hbudget F hdom hF

end SarnakK.Overlap
