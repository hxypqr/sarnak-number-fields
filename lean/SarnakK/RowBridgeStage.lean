module

public import SarnakK.RowBridgeEvaluation
public import SarnakK.RowBridgeFitting
public import SarnakK.RowBridgeData

/-!
# Producing a prefix observation from two consecutive window dictionaries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [NumberField K] [Fintype V] [Fintype J]
    {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {μ ρ : Measure (TimedOrbit K)} {v : V → 𝓞 K} {u : J → 𝓞 K}
    {η : ℝ} {m : Ideal (𝓞 K)}
local notation "Y" => TimedOrbit K
variable {R : ℕ → ℝ} {U : Ultrafilter ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [Nonempty J]
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) {T : Finset (𝓞 K)} [Nonempty ↥T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, principalRow T i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (D : Finset (J → ℝ)) (g : TimedOrbit K → J → ℝ)
    (hmem : ∀ y, g y ∈ D)
variable [Nonempty V] [∀ s, Nontrivial (I s)] [∀ i, Nontrivial (𝓞 K ⧸ p i)]
    [Fintype (𝓞 K ⧸ q)]
    (C : ∀ d, RowLink e Ω Ψ μ ρ v u η (rowModulus p d))
    (B : ∀ i, RowLink e Ω Ψ μ ρ v u η (principalRow T i))
    (E : Finset (V → ℝ)) (A : TimedOrbit K → V → ℝ) (hE : ∀ y, A y ∈ E)

include C B hmem hE in
set_option maxHeartbeats 6000000 in
/-- Build the upper observation from the two consecutive dictionaries
and the norm, volume and separation tests on their rows. -/
theorem TimedSamples.fit_stage (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hμ : 0 < μ.real Set.univ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hq₁ : ∀ i, IsCoprime q (p i)) (hq₂ : ∀ i, IsCoprime q (principalRow T i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hc : ∀ i j, IsCoprime (p i) (principalRow T j))
    (hw : ∀ b, 0 ≤ W b) (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (hv : Function.Injective v) (hg : Measurable g)
    (hA : Measurable A) (hD : D.Nonempty) (hD' : ∀ w ∈ D, ∀ j, |w j| ≤ 1)
    (hE' : ∀ w ∈ E, ∀ x, |w x| ≤ 1)
    {M δ : ℝ} (hM : ∀ b, W b ≤ M) (hm : (𝔼 b, W b) ≤ 1)
    (hd : RowSeparation p (principalRow T) v)
    (s : RowScale p (principalRow T) M (Fintype.card V))
    (he : UniformEnvelope (principalRow T) v W (RowCode p E) δ) :
    let upper := wordError e μ _ (row_period_ne hq hn hq₁ hp) (combinedWeight q p hq₁ hp W) v A
    Nonempty (PrefixFitData e μ T v W hq hN (RowCode p E) δ
      (rowWordCost e ρ hq p (principalRow T) hn hN W u g η upper +
        s.price (Fintype.card (↥D × ↥D)) (Fintype.card J))) := by
  let _ := hD.to_subtype
  have hF (i) := (B i).word_bound D hD'
  have table := ideal_fitting_table p (principalRow T) v hp hP hc hv hd s u
    (a := fun d => (C d).a) (f := fun i => (B i).a)
    (fun d => (C d).chart) (fun i => (B i).chart)
    (publicWeights q v W) (fun _ _ => hw _) (fun _ _ => hM _) (publicWeights_le v W hm)
    (fun d => (C d).word D) (fun i => (B i).word D) (fun d => (C d).word_bound D hD') hF
  have hh := h.evaluate_links hq p (principalRow T) hn hN W D g hmem C B E A hE
    hΩ hb hR hμ hs hρ hΨ hq₁ hq₂ hp hP hc hw hu hv hg (fun y => hD' _ (hmem y))
    hA (fun y => hE' _ (hE y)) table
  exact prefix_data_of_fitted_sample p hq hn hN W v (fun d => (C d).word D)
    (fun i => (B i).word D) E A hE hA hF he hh

end SarnakK.OrdinaryLaw
