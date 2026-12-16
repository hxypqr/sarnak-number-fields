module

public import SarnakK.TimedExchange

/-!
# Pulling an earlier word back along a translated row

Recover all coordinates of a timed state. The sign coordinates are
recovered identically, and the residue tower is recovered almost
everywhere on the sampled law. This permits an arbitrary measurable
earlier word, including one that depends on all the signs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter Topology
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {a : 𝓞 K}

private theorem undo_sign_bound (a : 𝓞 K) (y : Y) (r : K) :
    |weight .liouville a * readSign (r * (a : K)) y.2| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one .liouville a)).trans
    (abs_readSign_le _ _)

def undoTimed (e : Coordinates K) (ha : a ≠ 0) (y : Y) : Y :=
  ((timeMulEquiv e ha).symm y.1,
    (fun r => ⟨weight .liouville a * readSign (r * (a : K)) y.2,
      abs_le.mp (undo_sign_bound a y r)⟩,undoResidue e ha y.2.2))

theorem continuous_undoTimed (e : Coordinates K) (ha : a ≠ 0) :
    Continuous (undoTimed e ha) := by
  unfold undoTimed
  refine Continuous.prodMk ((timeMulEquiv e ha).symm.continuous.comp continuous_fst)
    (Continuous.prodMk (continuous_pi fun r => ?_)
      ((continuous_undoResidue e ha).comp (continuous_snd.comp continuous_snd)))
  have h : Continuous (fun y : Y => weight .liouville a * readSign (r * (a : K)) y.2) :=
    continuous_const.mul ((continuous_readSign _).comp continuous_snd)
  exact h.subtype_mk fun y => abs_le.mp (undo_sign_bound a y r)

theorem timedShift_cancel (e : Coordinates K) (b : 𝓞 K) (y : Y) :
    timedShift e (-b) (timedShift e b y) = y := by
  refine Prod.ext rfl ?_
  change shiftState e (-b) (shiftState e b y.2) = y.2
  rw [← shiftState_add,neg_add_cancel,shiftState_zero]

def rowPull (e : Coordinates K) (ha : a ≠ 0) (b : 𝓞 K) (y : Y) : Y :=
  undoTimed e ha (timedShift e b y)

def rowPush (e : Coordinates K) (a b : 𝓞 K) (z : Y) : Y :=
  timedShift e (-b) (timedDilate e a z)

theorem measurable_rowPull (e : Coordinates K) (ha : a ≠ 0) (b : 𝓞 K) :
    Measurable (rowPull e ha b) := by
  let _ := timed_borel K
  exact ((continuous_undoTimed e ha).comp (continuous_timedShift e b)).measurable

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.undo_timed (h : TimedSamples e Ω R l ν) (ha : a ≠ 0) :
    ∀ᵐ z ∂ν, undoTimed e ha (timedDilate e a z) = z := by
  have hr := ae_of_ae_map (μ := ν) measurable_snd.aemeasurable (h.forget.undo ha)
  filter_upwards [hr] with z hz
  refine Prod.ext ((timeMulEquiv e ha).symm_apply_apply z.1) (Prod.ext ?_ hz)
  funext r
  apply Subtype.ext
  change weight .liouville a * readSign (r * (a : K)) (dilateState e a z.2) = readSign r z.2
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  rw [readSign_dilateState,mul_div_cancel_right₀ _ ha',← mul_assoc,liouville_sign_mul ha,one_mul]

theorem TimedSamples.pull_push (h : TimedSamples e Ω R l ν) (ha : a ≠ 0) (b : 𝓞 K) :
    ∀ᵐ z ∂ν, rowPull e ha b (rowPush e a b z) = z := by
  filter_upwards [h.undo_timed ha] with z hz
  have he := timedShift_cancel e (-b) (timedDilate e a z)
  rw [neg_neg] at he
  rw [rowPull,rowPush,he,hz]

theorem TimedSamples.prediction_row (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0) (hR : Tendsto R l atTop)
    (ha : a ≠ 0) (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R l ν) (b : 𝓞 K) (i : K) :
    ∀ᵐ z ∂ν, prediction μ ((b : K) + (a : K) * i) (rowPush e a b z) =
      weight .liouville a * prediction ν i z := by
  have hs := h.prediction_shift hΩ hb hR (-b) ((b : K) + (a : K) * i)
  have hd := h.dilation hΩ hR ha hν
  have ht := hd.quasiMeasurePreserving.ae (ae_restrict_of_ae hs)
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have he : (b : K) + (a : K) * i + ((-b : 𝓞 K) : K) = (a : K) * i := by
    push_cast
    ring
  filter_upwards [ht,h.prediction_dilate hΩ hR ha hν ((a : K) * i)] with z hz hy
  simp only [Function.comp_apply,he] at hz
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ha'] at hy
  exact hz.trans hy

theorem TimedSamples.row_integral {U : Ultrafilter ℕ} (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (ha : a ≠ 0) (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R (U : Filter ℕ) ν)
    (b : 𝓞 K) (F : Y → ℝ) (hf : Measurable F) :
    (∫ y, markBase e a (timedData K (timedShift e b y)) * F y ∂μ) =
      ∫ z, F (rowPush e a b z) ∂ν := by
  let G (y : Y) := markBase e a (timedData K y) * F (timedShift e (-b) y)
  have hf' := hf.comp (h.stationary hΩ hb hR (-b)).measurable
  have hg : Measurable G := ((measurable_markBase e a).comp (measurable_timedData K)).mul hf'
  have hs := h.stationary hΩ hb hR b
  have he : (∫ y, G (timedShift e b y) ∂μ) = ∫ y, G y ∂μ := by
    rw [← integral_map hs.measurable.aemeasurable hg.aestronglyMeasurable,hs.map_eq]
  simpa only [G,timedShift_cancel,rowPush,Function.comp_apply] using
    he.trans (h.marked_integral hΩ hR ha hν (F ∘ timedShift e (-b)) hf')

end SarnakK.OrdinaryLaw
