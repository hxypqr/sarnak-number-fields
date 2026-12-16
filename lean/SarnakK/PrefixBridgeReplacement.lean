module

public import SarnakK.RowBridgeCRT

/-!
# Replacing the truncated initial weight

The approximation error may depend on every coordinate. Only the
discarded weight and the remaining prefix marks need coprime moduli.
This gives the full cost of the replacement on a timed window without
any uniform bound for the product of the prefix marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem prefix_residue_integrable (e : Coordinates K)
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) [Fintype (𝓞 K ⧸ q)]
    (g : (𝓞 K ⧸ q) → ℝ) {E : Y → ℝ} (hE : Integrable E μ) :
    Integrable (fun y => g (readIdeal e q hq y.2) * E y) μ := by
  letI := timed_borel K
  have hm := (continuous_readIdeal e q hq g).comp (continuous_snd : Continuous (fun y : Y => y.2))
  refine (hE.norm.const_mul (∑ z, ‖g z‖)).mono'
    (hm.measurable.aestronglyMeasurable.mul hE.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem TimedSamples.replace_prefix (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {q p : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hp : p ≠ ⊥) (hc : IsCoprime q p)
    [Fintype (𝓞 K ⧸ q)] [Fintype (𝓞 K ⧸ p)]
    (G W : (𝓞 K ⧸ q) → ℝ) (L : (𝓞 K ⧸ p) → ℝ)
    (hw : ∀ z, W z ≤ G z) (hl : ∀ z, 0 ≤ L z)
    (hg : (𝔼 z, G z) = 1) (hm : (𝔼 z, L z) = 1)
    (E : Y → ℝ) (hE : Integrable E μ) (he : ∀ᵐ y ∂μ, E y ≤ 4) :
    (∫ y, G (readIdeal e q hq y.2) * (L (readIdeal e p hp y.2) * E y) ∂μ) ≤
    (∫ y, W (readIdeal e q hq y.2) * (L (readIdeal e p hp y.2) * E y) ∂μ) +
      4 * (μ.real Set.univ * (1 - 𝔼 z, W z)) := by
  have hf := prefix_residue_integrable e hp L hE
  have hi := prefix_residue_integrable e hq G hf
  have hj := prefix_residue_integrable e hq W hf
  let g := fun z => G z - W z
  have hd := h.coprime_product hs hq hp hc g L
  have ht : (𝔼 z, g z) = 1 - 𝔼 z, W z := by
    unfold g
    rw [Finset.expect_sub_distrib,hg]
  rw [ht,hm,mul_one] at hd
  have hk : Integrable (fun y => g (readIdeal e q hq y.2) * L (readIdeal e p hp y.2)) μ := by
    have hl' : Integrable (fun y => L (readIdeal e p hp y.2)) μ := by
      simpa only [mul_one] using prefix_residue_integrable e hp L
        (integrable_const (μ := μ) (1:ℝ))
    exact prefix_residue_integrable e hq g hl'
  rw [← hd,← integral_const_mul,← integral_add hj (hk.const_mul 4)]
  refine integral_mono_ae hi (hj.add (hk.const_mul 4)) ?_
  filter_upwards [he] with y hy
  let x := readIdeal e q hq y.2
  let z := readIdeal e p hp y.2
  change G x * (L z * E y) ≤ W x * (L z * E y) + 4 * ((G x - W x) * L z)
  linarith only [mul_le_mul_of_nonneg_left hy
    (mul_nonneg (sub_nonneg.mpr (hw x)) (hl z))]

end SarnakK.OrdinaryLaw
