module

public import SarnakK.TimedMove
public import SarnakK.FiniteExterior
public import SarnakK.TimedRestrict
public import SarnakK.PredictionProduct
public import SarnakK.SwapAvoidance

/-!
# Transport a cylinder through a pair of primes

The smaller law uses the left prime. On its divisibility slice, pull
the sample back and multiply by the right prime. Both prime signs are
minus one. The predictions then agree, even if the inverse window on
the right is strictly larger. The resulting integral comparison has
constant one for the volume-normalized laws.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)
local notation "Y" => TimedOrbit K

theorem timeMul_preimage_null (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0)
    {Ω : Set V} (hb : volume (frontier Ω) = 0) :
    volume (frontier ((timeMul e a) ⁻¹' Ω)) = 0 := by
  let T := timeMulEquiv e ha
  change volume (frontier (T.toHomeomorph ⁻¹' Ω)) = 0
  rw [← T.toHomeomorph.preimage_frontier]
  change volume (T ⁻¹' frontier Ω) = 0
  rw [Measure.addHaar_preimage_continuousLinearEquiv volume T,hb,mul_zero]

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.marked_integral (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R (U : Filter ℕ) atTop)
    {p : 𝓞 K} (hp : p ≠ 0)
    (hν : TimedSamples e ((timeMul e p) ⁻¹' Ω) R (U : Filter ℕ) ν)
    (g : Y → ℝ) (hg : Measurable g) :
    (∫ x, markBase e p (timedData K x) * g x ∂μ) =
      ∫ z, g (timedDilate e p z) ∂ν := by
  have hd := h.dilation hΩ hR hp hν
  rw [← integral_map hd.measurable.aemeasurable hg.aestronglyMeasurable,hd.map_eq,
    ← integral_indicator (timedSlice_measurable e p hp)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change markBase e p (timedData K x) * g x = _
  rcases markBase_zero_or_one e p (timedData K x) with hx | hx
  · have hn : x ∉ timedSlice e p hp := by
      change dividesState e p hp x.2 ≠ 1
      rw [← markBase_timedData e p hp x,hx]
      exact zero_ne_one
    rw [Set.indicator_of_notMem hn,hx,zero_mul]
  · have hm : x ∈ timedSlice e p hp := (markBase_timedData e p hp x).symm.trans hx
    rw [Set.indicator_of_mem hm,hx,one_mul]

variable {J : Finset K}

def fitWord (f : D × (↥J → ℝ) → ℝ) (x : Y) : ℝ :=
  f (timedData K x, fun j => timedSign j.val x)

def moveWord (e : Coordinates K) (p q : 𝓞 K) (f : D × (↥J → ℝ) → ℝ) (x : Y) : ℝ :=
  f (moveBase e p q (timedData K x), fun j => timedSign ((p : K) / q * j.val) x)

theorem fitWord_measurable {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (fitWord f) :=
  hf.comp ((measurable_timedData K).prodMk
    (measurable_pi_iff.mpr fun j => timedSign_measurable j.val))

theorem moveWord_measurable (e : Coordinates K) (p q : 𝓞 K)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (moveWord e p q f) :=
  hf.comp (((measurable_moveBase e p q).comp (measurable_timedData K)).prodMk
    (measurable_pi_iff.mpr fun j => timedSign_measurable ((p : K) / q * j.val)))

theorem moveWord_avoids (e : Coordinates K) (p q : 𝓞 K)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) {E : Finset K}
    (hr : ∀ j ∈ J, (p : K) / q * j ∉ E) :
    Measurable[finiteExterior E] (moveWord e p q f) := by
  let _ : MeasurableSpace (TimedOrbit K) := finiteExterior E
  have ha : Measurable[finiteExterior E] (timedData K) :=
    (timedData_visible K).mono le_sup_left le_rfl
  have hb : Measurable[finiteExterior E]
      (fun x => fun j : ↥J => timedSign ((p : K) / q * j.val) x) :=
    measurable_pi_iff.mpr fun j => outside_visible (hr _ j.property)
  exact hf.comp (((measurable_moveBase e p q).comp ha).prodMk hb)

theorem moveWord_away (e : Coordinates K) (p q : 𝓞 K)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) {r : K}
    (hr : ∀ j ∈ J, (p : K) / q * j ≠ r) :
    Measurable[omitting (timedBase K) timedSign r] (moveWord e p q f) := by
  rw [← finiteExterior_singleton]
  exact moveWord_avoids e p q hf (fun j hj h => hr j hj (Finset.mem_singleton.mp h))

theorem TimedSamples.moveWord_dilate (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    {p q : 𝓞 K} (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (f : D × (↥J → ℝ) → ℝ) :
    ∀ᵐ z ∂μ, moveWord e p q f (timedDilate e p z) = fitWord f (timedDilate e q z) := by
  filter_upwards [h.moveBase_dilate (PrimeTransfer.prime_sign hp).1 q] with z hz
  unfold moveWord fitWord
  rw [hz]
  refine congrArg (fun v : ↥J → ℝ => f (timedData K (timedDilate e q z),v)) ?_
  funext j
  exact swap_read hq hp (fun t => timedSign t z) j.val

set_option maxHeartbeats 1500000 in
theorem TimedSamples.exchange_error (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    {p q : 𝓞 K} (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hs : (timeMul e p) ⁻¹' Ω ⊆ (timeMul e q) ⁻¹' Ψ)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) (hf' : ∀ u, |f u| ≤ 1)
    {M : ℝ} (hM : 0 < M) :
    (∫ x, markBase e p (timedData K x) / M * |prediction μ 0 x - moveWord e p q f x| ∂μ) ≤
    ∫ x, markBase e q (timedData K x) / M * |prediction ν 0 x - fitWord f x| ∂ν := by
  obtain ⟨hp₀,hp'⟩ := PrimeTransfer.prime_sign hp
  obtain ⟨hq₀,hq'⟩ := PrimeTransfer.prime_sign hq
  have hl := timeMul_preimage_bounded e hp₀ hΩ
  have hr := timeMul_preimage_bounded e hq₀ hΨ
  obtain ⟨ξ,hξ,_⟩ := timed_limit e _ hl R U hR
  obtain ⟨θ,hθ,_⟩ := timed_limit e _ hr R U hR
  have hn := timeMul_preimage_null e hp₀ hb
  have hle : (ξ : Measure Y) ≤ (θ : Measure Y) := by
    rw [← hξ.restrict hr hs hn hR hθ]
    exact Measure.restrict_le_self
  let g (x : Y) := |prediction μ 0 x - moveWord e p q f x|
  let k (x : Y) := |prediction ν 0 x - fitWord f x|
  have hg : Measurable g := ((prediction_measurable μ 0).sub (moveWord_measurable e p q hf)).abs
  have hk : Measurable k := ((prediction_measurable ν 0).sub (fitWord_measurable hf)).abs
  have hd := hν.dilation hΨ hR hq₀ hθ
  have hk' : Integrable (fun z => k (timedDilate e q z)) (θ : Measure Y) := by
    have hi : Integrable k ν := by
      refine (integrable_const (μ := ν) (2 : ℝ)).mono' hk.aestronglyMeasurable ?_
      filter_upwards [prediction_bound ν 0] with x hx
      unfold k
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans ((add_le_add hx (show |fitWord f x| ≤ 1 from hf' _)).trans
        (by norm_num))
    exact hd.integrable_comp_of_integrable hi.restrict
  simp only [div_mul_eq_mul_div,integral_div]
  rw [h.marked_integral hΩ hR hp₀ hξ g hg, hν.marked_integral hΨ hR hq₀ hθ k hk]
  apply div_le_div_of_nonneg_right _ hM.le
  refine le_trans ?_ (integral_mono_measure hle (Eventually.of_forall
    (fun z => show 0 ≤ k (timedDilate e q z) from abs_nonneg _)) hk')
  apply le_of_eq
  refine integral_congr_ae ?_
  have hu := h.prediction_dilate hΩ hR hp₀ hξ 0
  have hv := hν.prediction_dilate hΨ hR hq₀ hθ 0
  filter_upwards [hu,ae_mono hle hv,hξ.predict_restrict hr hs hn hR hθ 0,
    hξ.moveWord_dilate hp hq f] with z hz hy ha hw
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,zero_div,hp',hq'] at hz hy
  unfold g k
  rw [hz,hy,ha,hw]

end SarnakK.OrdinaryLaw
