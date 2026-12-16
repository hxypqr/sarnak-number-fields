module

public import SarnakK.RowBridgeTransfer

/-!
# The two-level fitting bound in terms of the original word errors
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
variable [DecidableEq T] [∀ i, Nontrivial (𝓞 K ⧸ p i)]
    [Fintype (𝓞 K ⧸ q)] [Nonempty ↥D]
    (C : ∀ d, RowLink e Ω Ψ μ ρ v u η (rowModulus p d))
    (B : ∀ i, RowLink e Ω Ψ μ ρ v u η (P i))
    (E : Finset (V → ℝ)) (A : TimedOrbit K → V → ℝ) (hE : ∀ y, A y ∈ E)

include hmem in
set_option maxHeartbeats 5400000 in
theorem TimedSamples.evaluate_links (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hμ : 0 < μ.real Set.univ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hq₁ : ∀ i, IsCoprime q (p i)) (hq₂ : ∀ i, IsCoprime q (P i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j))) (hc : ∀ i j, IsCoprime (p i) (P j))
    (hw : ∀ b, 0 ≤ W b) (hu : ∀ t, IsUnit t → ∀ b, W (t * b) = W b)
    (hv : Function.Injective v) (hg : Measurable g) (hG : ∀ y i, |g y i| ≤ 1)
    (hA : Measurable A) (hA' : ∀ y x, |A y x| ≤ 1)
    {δ : ℝ}
    (table : HasFittingTable (required P v) (publicWeights q v W)
      (compositeVector (required p v)) (fun b => compositeTest (required p v)
        (publicWeights q v W b)) (fun d => (C d).word D) (fun i => (B i).word D) δ) :
    let L := timedBill e hq P hN v (publicWeights q v W)
      (fittedSample p P W v (fun d => (C d).word D) (fun i => (B i).word D)
        E A hE e hq hn hN) (shiftedTarget e v (predictionWord μ))
    let upper := wordError e μ _ (row_period_ne hq hn hq₁ hp) (combinedWeight q p hq₁ hp W) v A
    Integrable L μ ∧ (∫ y, L y ∂μ) ≤ μ.real Set.univ *
      (rowWordCost e ρ hq p P hn hN W u g η upper + δ) := by
  intro L upper
  have hr := row_period_ne hq hn hq₁ hp
  let _ := quotientAlphabet hr
  obtain ⟨hi,he⟩ := h.anchor_cost p hq hn W v hμ hq₁ hp hr A hA hA'
  have hq' : ∀ i, IsCoprime q (Sum.elim p P i) := Sum.rec hq₁ hq₂
  have hr' := row_period_ne hq (jointNe hn hN) hq' (jointCoprime hp hP hc)
  have hcomp (d) := (C d).transfer hq p P hn hN W D g hmem h hΩ hb hR hμ hρ hΨ hr'
    (joint_suffix_le p P q d) (IdealLaw.coprime_all _ (fun j => p ⟨j,d j⟩) (fun j => hq₁ _))
    hw hu hv hg hG
  have htop (i) := (B i).transfer hq p P hn hN W D g hmem h hΩ hb hR hμ hρ hΨ hr'
    (joint_top_le p P q i) (hq₂ i) hw hu hv hg hG
  let cost (G : (∀ i, 𝓞 K ⧸ Sum.elim p P i) → ℝ) :=
    η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W G u g
  refine h.sample_fitting p P hq hn hN W v (fun d => (C d).word D) (fun i => (B i).word D)
    E A hE (fun d => (C d).chart.ne) hΩ hb hR hs hμ hq₁ hq₂ hp hP hc hA table
    (fun y d => (C d).pick D g hmem y) (fun y i => (B i).pick D g hmem y)
    (fun d => cost (suffixExtra p P d)) (fun _ => cost (topExtra p P))
    (fun _ => cost (averageExtra p P)) (fun i => cost (omittedExtra p P i))
    ⟨hi,he.le⟩ ?_ ?_ ?_ ?_
  · exact fun d => hcomp d _ (suffixExtra_nonneg p P d)
      (suffixExtra_dilate p P hp d (C d).chart.generated)
  · intro d
    refine hcomp d _ (topExtra_nonneg p P) (topExtra_dilate p P ?_)
    intro i
    rw [(C d).chart.generated]
    exact IdealLaw.coprime_all _ (fun j => p ⟨j,d j⟩) (fun j => (hc _ i).symm)
  · intro i
    refine htop i _ (averageExtra_nonneg p P) (averageExtra_dilate p P ?_)
    intro j
    rw [(B i).chart.generated]
    exact hc j i
  · exact fun i => htop i _ (omittedExtra_nonneg p P i)
      (omittedExtra_dilate p P hP i (B i).chart.generated)

end SarnakK.OrdinaryLaw
