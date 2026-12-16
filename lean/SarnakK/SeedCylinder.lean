module

public import SarnakK.TimedExchange

/-!
# Initial cylinder readings at composite divisors

An upper sample uses the actual inverse time map and the coherent inverse
residues. Each sign query is at d times the original fractional site.
Both occurrences of the Liouville factor are required for composite d.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField MeasureTheory Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {J : Finset K}
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {p : 𝓞 K}
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

def seedBase (e : Coordinates K) (hp : p ≠ 0) (x : D) : D :=
  ((timeMulEquiv e hp).symm x.1,undoResidue e hp x.2)

theorem measurable_seedBase (e : Coordinates K) (hp : p ≠ 0) :
    Measurable (seedBase e hp) := by
  let _ : Countable ℕ+ := PNat.coe_injective.countable
  have h : Continuous (seedBase e hp) :=
    ((timeMulEquiv e hp).symm.continuous.comp continuous_fst).prodMk
      ((continuous_undoResidue e hp).comp continuous_snd)
  exact h.measurable

theorem TimedSamples.seedBase_dilate (h : TimedSamples e Ω R l μ) (hp : p ≠ 0) :
    ∀ᵐ z ∂μ, seedBase e hp (timedData K (timedDilate e p z)) = timedData K z := by
  filter_upwards [ae_of_ae_map (μ := μ) measurable_snd.aemeasurable (h.forget.undo hp)]
    with z hz
  exact Prod.ext ((timeMulEquiv e hp).symm_apply_apply z.1) hz

def seedRead (e : Coordinates K) (hp : p ≠ 0) (f : D × (↥J → ℝ) → ℝ) (y : Y) : ℝ :=
  weight .liouville p * f (seedBase e hp (timedData K y),
    fun j => weight .liouville p * timedSign (j.val * (p : K)) y)

theorem seedRead_measurable (e : Coordinates K) (hp : p ≠ 0)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) : Measurable (seedRead e hp f) :=
  measurable_const.mul (hf.comp (((measurable_seedBase e hp).comp (measurable_timedData K)).prodMk
    (measurable_pi_iff.mpr fun j => measurable_const.mul (timedSign_measurable (j.val * (p : K))))))

theorem seedRead_bound (e : Coordinates K) (hp : p ≠ 0)
    {f : D × (↥J → ℝ) → ℝ} (hf : ∀ u, |f u| ≤ 1) (y : Y) : |seedRead e hp f y| ≤ 1 := by
  rw [seedRead,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one _ _)).trans (hf _)

theorem TimedSamples.seedRead_dilate (h : TimedSamples e Ω R l μ)
    (hp : p ≠ 0) (f : D × (↥J → ℝ) → ℝ) :
    ∀ᵐ z ∂μ, seedRead e hp f (timedDilate e p z) = weight .liouville p * fitWord f z := by
  have hp' : (p : K) ≠ 0 := by exact_mod_cast hp
  filter_upwards [h.seedBase_dilate hp] with z hz
  unfold seedRead fitWord
  rw [hz]
  refine congrArg (fun w : ↥J → ℝ => weight .liouville p * f (timedData K z,w)) ?_
  funext j
  change weight .liouville p * (weight .liouville p *
    timedSign (j.val * (p : K) / (p : K)) z) = _
  rw [mul_div_cancel_right₀ _ hp',← mul_assoc,liouville_sign_mul hp,one_mul]

end SarnakK.OrdinaryLaw
