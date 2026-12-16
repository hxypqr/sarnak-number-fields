module

public import SarnakK.RowBridgeError

/-!
# Removing top divisibility marks on an inner time window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
open PrimeTransfer
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {W C : TimedOrbit K → ℝ} {B : ℝ}

set_option maxHeartbeats 800000 in
theorem TimedSamples.drop_top_row (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    {p : 𝓞 K} (hp : Prime (Ideal.span {p})) (hs : Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hw : Measurable W) (hw₀ : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    (hc : Measurable C) (hu : ∀ y, |C y| ≤ 1)
    (hinv : ∀ᵐ y ∂μ, W (timedDilate e p y) = W y) :
    (∫ y, W y * (C (timedDilate e p y) + prediction μ 0 y)^2 ∂μ) ≤
      ∫ y, topRowError e p W C ν y ∂ν := by
  obtain ⟨hne,hsign⟩ := prime_sign hp
  let g (y : Y) := W y * (C y - prediction ν 0 y)^2
  have hg : Measurable g := hw.mul ((hc.sub (prediction_measurable ν 0)).pow_const 2)
  have hg₀ (y : Y) : 0 ≤ g y := mul_nonneg (hw₀ y) (sq_nonneg _)
  have he : (∫ y, W y * (C (timedDilate e p y) + prediction μ 0 y)^2 ∂μ) =
      ∫ y, g (timedDilate e p y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hinv,h.lift_prediction hb hR hν hΨ hne hs 0] with y hy hf
    rw [mul_zero,hsign,neg_one_mul] at hf
    unfold g
    rw [hy,hf,sub_neg_eq_add]
  rw [he,← h.masked_map hb hR hν hΨ hne hs g hg]
  have ht (y : Y) : 0 ≤ timeMask e Ω p y.1 := by
    rw [timeMask,dite_eq_left hne,Set.indicator]
    split <;> norm_num
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (markBase_nonneg _ _ _) (mul_nonneg (ht y) (hg₀ y)))
    (topRowError_integrable e p hw hw₀ hB hc hu) ?_
  filter_upwards with y
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hg₀ y) (abs_le.mp (timeMask_bound _ _ _ _)).2)
    (markBase_nonneg _ _ _)

set_option maxHeartbeats 1000000 in
theorem TimedSamples.drop_top (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (T : Finset (𝓞 K)) (hp : ∀ p ∈ T, Prime (Ideal.span {p}))
    (hs : ∀ p ∈ T, Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hw : Measurable W) (hw₀ : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B)
    (hc : Measurable C) (hu : ∀ y, |C y| ≤ 1)
    (hinv : ∀ p ∈ T, ∀ᵐ y ∂μ, W (timedDilate e p y) = W y)
    {d : ℝ} (hd : 0 ≤ d) (hl : ∀ i : ↥T, d ≤ (Ideal.absNorm (principalRow T i) : ℝ)) :
    d * (𝔼 i : ↥T, ∫ y, W y * (C (timedDilate e i.val y) + prediction μ 0 y)^2 ∂μ) ≤
      ∫ y, markedError e T W C (prediction ν 0) y ∂ν := by
  rw [(markedError_integral (ν := ν) e T hw hw₀ hB hc hu).2,Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => ?_
  have h₁ := h.drop_top_row hb hR hν hΨ (hp _ i.property) (hs _ i.property)
    hw hw₀ hB hc hu (hinv _ i.property)
  refine (mul_le_mul_of_nonneg_left h₁ hd).trans (mul_le_mul_of_nonneg_right (hl i) ?_)
  exact integral_nonneg fun y =>
    mul_nonneg (markBase_nonneg _ _ _) (mul_nonneg (hw₀ y) (sq_nonneg _))

end SarnakK.OrdinaryLaw
