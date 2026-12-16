module

public import SarnakK.RowBridgeEnvelopeCost
public import SarnakK.RowBridgeSizes
public import SarnakK.RowBridgeLabels
public import SarnakK.RecordCost

/-!
# Uniform constants for fitting on an integral coordinate box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- The threshold and constants are chosen independently of all the
tuples, dictionaries, moduli and observation sites. -/
structure RowAnalysis (e : Coordinates K) where
  C : ℝ
  c : ℝ
  d₀ : ℝ
  d₁ : ℝ
  threshold : ℝ
  count : PrefixIdealBound K C
  count_ge : 1 ≤ C
  pos : 0 < c
  pos₀ : 0 < d₀
  pos₁ : 0 < d₁
  diameter : ∀ R : ℝ, 0 ≤ R → ∀ a : 𝓞 K, (∀ j, |(e a j : ℝ)| ≤ R) →
    (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ d₀ * R ^ Module.finrank ℚ K
  envelope : ∀ R : ℝ, threshold ≤ R →
    ∀ {V T S : Type} [Fintype V] [Nonempty V] [Fintype T] [DecidableEq T] [Nonempty T]
      [Fintype S] [DecidableEq S] {I : S → Type}
      [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
      (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
      (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
      (v : V → 𝓞 K) {q : Ideal (𝓞 K)} (W : (𝓞 K ⧸ q) → ℝ) (E : Finset (V → ℝ))
      {N B C b ε : ℝ},
      E.Nonempty → Function.Injective P → (∀ i, (P i).IsPrime) → 0 < N →
      (∀ i, N ≤ (Ideal.absNorm (P i) : ℝ)) → (∀ i, (Ideal.absNorm (P i) : ℝ) ≤ 2 * N) →
      Function.Injective v → (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ R) →
      d₁ * R ^ Module.finrank ℚ K < N * N →
      0 < C → 0 < b → 0 < ε → ε ≤ 1/2 →
      Real.log (2 * (E.card : ℝ)) + (∑ i, Real.log (Ideal.absNorm (p i))) ≤
        Fintype.card T * ε^2 →
      (∀ y, 0 ≤ W y) → (∀ y, W y ≤ B) →
      B * (2 * N) * (1 + c * R ^ Module.finrank ℚ K / N) / Fintype.card V ≤ C →
      B * (2 * N * (2 * N)) / Fintype.card V ≤ Fintype.card T * b →
      UniformEnvelope P v W (RowCode p E) (recordCost (Fintype.card T) C b ε)

theorem row_analysis (e : Coordinates K) : Nonempty (RowAnalysis e) := by
  obtain ⟨C,hC,hcount⟩ := prefix_ideal_count K
  obtain ⟨d₀,h₀,hdiam⟩ := coordinate_norm_cap e
  obtain ⟨c,d₁,hc,h₁,h⟩ := row_envelope e
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  exact ⟨⟨C,c,d₀,d₁,R,hcount,hC,hc,h₀,h₁,hdiam,hR⟩⟩

omit [NumberField K] in
theorem UniformEnvelope.mono {V T : Type} [Fintype V] [Fintype T] [DecidableEq T]
    {q : Ideal (𝓞 K)} {P : T → Ideal (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ P i)]
    {v : V → 𝓞 K} {W : (𝓞 K ⧸ q) → ℝ} {J : Type} {δ δ' : ℝ}
    (h : UniformEnvelope P v W J δ) (hd : δ ≤ δ') : UniformEnvelope P v W J δ' := by
  intro A hA b
  obtain ⟨g,hg,hup⟩ := h A hA b
  exact ⟨g,hg.trans hd,hup⟩

/-- The cost is at most 456 times the tolerance if b and Cτ are
below the tolerance and the number of primes pays for the tail. -/
theorem recordCost_small {M C b τ ε : ℝ}
    (hm : 0 < M) (hc : 0 ≤ C) (hb : 0 < b)
    (hlog : b * Real.log M ≤ C / 2) (h₁ : b ≤ ε) (h₂ : C * τ ≤ ε) :
    recordCost M C b τ ≤ 456 * ε := by
  have h := (recordCost_tail (ε := τ) hm hc hb hlog).2
  linarith

end SarnakK.OrdinaryLaw
