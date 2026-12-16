module

public import SarnakK.RowBridgeLink
public import SarnakK.RowBridgeSample
public import SarnakK.LawEntropyRowCost

/-!
# Using pulled-back signed words as the competitors in the fitting estimate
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
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) {T : Type} [Fintype T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
    (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (D : Finset (J → ℝ)) (g : TimedOrbit K → J → ℝ)
    (hmem : ∀ y, g y ∈ D)

omit [DecidableEq S] [∀ s, DecidableEq (I s)] [∀ l, Fintype (𝓞 K ⧸ p l)]
    [∀ i, Fintype (𝓞 K ⧸ P i)] in
set_option maxHeartbeats 2000000 in
theorem RowLink.transfer (L : RowLink e Ω Ψ μ ρ v u η m)
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hm : 0 < μ.real Set.univ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hr : (q ⊓ ⨅ i, Sum.elim p P i) ≠ ⊥)
    (hl : (q ⊓ ⨅ i, Sum.elim p P i) ≤ m) (hc : IsCoprime q m)
    (hw : ∀ b, 0 ≤ W b) (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (hv : Function.Injective v) (hg : Measurable g) (hG : ∀ y i, |g y i| ≤ 1)
    (F : (∀ i, 𝓞 K ⧸ Sum.elim p P i) → ℝ) (hf : ∀ z, 0 ≤ F z)
    (hinv : ∀ z, F (fun i => Ideal.Quotient.mk (Sum.elim p P i) L.a * z i) = F z) :
    RowLossBound μ
      (sampleLoss e μ hq p P hn hN W L.chart.ne F v (fun y => L.word D (L.pick D g hmem y)))
      (η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W F u g) :=
  h.signedLoss_bound hΩ hb hR hm hρ hΨ L.inside hq (jointNe hn hN) hr inf_le_left
    (fun i => inf_le_right.trans (iInf_le _ i)) hl hc W hw hu L.chart hv F hf hinv
    D g hmem hg hG L.ratio

omit [NumberField K] [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)]
  [∀ s, DecidableEq (I s)] [∀ l, Fintype (𝓞 K ⧸ p l)] [Fintype T]
  [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem joint_top_le (q : Ideal (𝓞 K)) (i : T) :
    (q ⊓ ⨅ l, Sum.elim p P l) ≤ P i :=
  inf_le_right.trans (iInf_le (Sum.elim p P) (.inr i))

omit [NumberField K] [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)]
  [∀ s, DecidableEq (I s)] [∀ l, Fintype (𝓞 K ⧸ p l)] [Fintype T]
  [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem joint_suffix_le (q : Ideal (𝓞 K)) (d : ∀ s, I s) :
    (q ⊓ ⨅ l, Sum.elim p P l) ≤ rowModulus p d :=
  le_iInf fun i => inf_le_right.trans (iInf_le (Sum.elim p P) (.inl ⟨i,d i⟩))

end SarnakK.OrdinaryLaw
