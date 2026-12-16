module

public import SarnakK.LawEntropyStage

/-!
# An entropy iteration on actual two-hit weights

Fix the cells for one stage. The old weight includes the volume divisor.
The same new dictionary works for arbitrary square-integrable targets.
The overlap condition refers only to congruence hits, without the
exclusion factors. The input error on the right uses only the preceding
messages and the prescribed row readings.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open MeasureTheory SarnakK.Information
open scoped Classical

variable {Ω B V S : Type} [MeasurableSpace Ω] [Fintype B] [Nonempty B]
    [Fintype V] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)]
    {Z : ∀ s, I s → Type} [∀ s i, Fintype (Z s i)] [∀ s i, Nontrivial (Z s i)]

local notation "cap" => ((2:ℝ) ^ Fintype.card S)⁻¹

set_option maxHeartbeats 1600000 in
theorem stage_dictionary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ∀ s i, Z s i) (z : B → V → ∀ s i, Z s i) (W : B → V → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hw : ∀ b v, 0 ≤ W b v) (hW : ∀ b v, W b v ≤ M)
    (A : S → ℝ) (hA : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ A s)
    (hg : ∀ b d j, d ≠ j → Set.Subsingleton {v | rowHits a z b v d ∧ rowHits a z b v j})
    {H : (∀ s, I s) → Type} [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]
    (u : Ω → B) (msg : Ω → ∀ d, H d)
    (hu : ∀ b, MeasurableSet {t | u t = b})
    (ha : ∀ d x, MeasurableSet {t | msg t d = x})
    (ht : (∫ t, ∑ v, W (u t) v * ∏ s, L (a s) (z (u t) v s) ∂μ) ≤ 1)
    (c : (∀ s, I s) → ℝ) (hc : ∀ d, Real.log (Fintype.card (H d)) ≤ c d)
    {θ : ℝ} (hθ : 0 < θ)
    (f : ∀ d, B → V → H d → ℝ) (hf : ∀ d b v x, |f d b v x| ≤ 1) :
    ∃ D : Finset (V → ℝ), D.Nonempty ∧
      Real.log (2 * (D.card : ℝ)) ≤ Real.log (2 * (Fintype.card B : ℝ)) + θ * ∑ d, c d ∧
      (∀ w ∈ D, ∀ v, |w v| ≤ 1) ∧
      ∃ w : Ω → V → ℝ, Measurable w ∧ (∀ t, w t ∈ D) ∧
        ∀ Y : V → Ω → ℝ, (∀ v, Integrable (Y v) μ) →
          (∀ v, Integrable (fun t => (Y v t)^2) μ) →
          Real.sqrt (∫ t, ∑ v, (W (u t) v * ∏ s, L (a s) (z (u t) v s)) *
            (Y v t - w t v)^2 ∂μ) ≤
          Real.sqrt (∫ t, ∑ v, ∑ d, stageWeights a z W (u t) v d *
            (Y v t - f d (u t) v (msg t d))^2 ∂μ) +
          2 * Real.sqrt cap + Real.sqrt (Real.sqrt
            (8 * ((∑ d, stageBound Z M A d * cap * c d) / θ))) := by
  have hm := joint_of_messages u msg hu ha
  have hπ := stageWeights_nonneg a z W hw
  have hc' := stageWeights_cap a z W hw
  have he : (∫ t, ∑ v, ∑ d, stageWeights a z W (u t) v d ∂μ) ≤ 1 := by
    simpa only [← stageWeights_sum,siteMass] using ht
  have hb : 0 ≤ cap := by positivity
  have hU := stageBound_nonneg (Z := Z) hM A hA
  have hω := overlap_envelope _ hπ hb hc' _ hU (stageWeights_bound a z W hM hW A hA)
    (stageWeights_overlap a z W hg)
  obtain ⟨G,hG,h⟩ := law_entropy_step μ u msg hm _ hπ he hb hc'
    (fun _ d => stageBound Z M A d * cap) (fun _ d => mul_nonneg (hU d) hb) hω c hc hθ
  obtain ⟨C,hC,herr⟩ := h f hf
  obtain ⟨D,hD,hcost,hbound,hmeas,hmem⟩ := table_dictionary u msg hm G c hc hG C hC
  refine ⟨D,hD,hcost,hbound,fun t v => C (u t) v (fun i => msg t i.val),hmeas,hmem,?_⟩
  intro Y hy h2
  simpa only [stageWeights_sum,integral_const,probReal_univ,one_smul] using herr Y hy h2

end SarnakK.CellLaw
