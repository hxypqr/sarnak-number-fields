module

public import SarnakK.TimedBase
public import SarnakK.UndoDilation
public import SarnakK.ExteriorPullback

/-!
# Equivariance of exterior predictions for the sampled law

The base remembers time and all integral residues. Multiplication
on a product of residue spaces could lose information at inconsistent
states. The recovery map is only asserted to recover the original data
almost everywhere for the actual empirical limit.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical ENNReal

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def timedSign (r : K) (x : Y) : ℝ := readSign r x.2

def prediction (μ : Measure Y) (r : K) : Y → ℝ :=
  μ[timedSign r | omitting (timedBase K) timedSign r]

theorem timedSign_measurable (r : K) : Measurable (timedSign r) := by
  letI := timed_borel K
  exact ((continuous_readSign r).comp continuous_snd).measurable

theorem timedSign_integrable (μ : Measure Y) [IsFiniteMeasure μ] (r : K) :
    Integrable (timedSign r) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' (timedSign_measurable r).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_readSign_le r x.2)

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.prediction_shift (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (a : 𝓞 K) (r : K) :
    prediction μ r ∘ timedShift e a =ᵐ[μ] prediction μ (r + (a : K)) := by
  have he (i : K) : timedSign i ∘ timedShift e a =
      (1 : ℝ) • timedSign (Equiv.addRight (a : K) i) := by
    rw [one_smul]
    rfl
  have ht := conditional_reindex (h.stationary hΩ hb hR a) (Equiv.addRight (a : K))
    one_ne_zero (timedBase_shift e a) he (timedBase_le K) timedSign_measurable r
    (timedSign_integrable μ r)
  rw [one_smul] at ht
  exact ht

private theorem recover_public (h : TimedSamples e Ω R l ν)
    {a : 𝓞 K} (ha : a ≠ 0) :
    ∃ p : Y → V × ResidueTower K,
      Measurable[(timedBase K).comap (timedDilate e a)] p ∧ timedData K =ᵐ[ν] p := by
  let g (z : V × ResidueTower K) := ((timeMulEquiv e ha).symm z.1,undoResidue e ha z.2)
  have hg : Measurable g := by
    have ht : Measurable (timeMulEquiv e ha).symm := (timeMulEquiv e ha).symm.continuous.measurable
    have hr : Measurable (undoResidue e ha) := by
      letI : Countable ℕ+ := PNat.coe_injective.countable
      exact (continuous_undoResidue e ha).measurable
    exact (ht.comp measurable_fst).prodMk (hr.comp measurable_snd)
  refine ⟨g ∘ (timedData K ∘ timedDilate e a),?_,?_⟩
  · unfold timedBase
    rw [MeasurableSpace.comap_comp]
    exact hg.comp (comap_measurable _)
  · have hu := h.forget.undo ha
    have hv := ae_of_ae_map (μ := ν) measurable_snd.aemeasurable hu
    refine hv.mono fun x hx => ?_
    exact Prod.ext ((timeMulEquiv e ha).symm_apply_apply x.1).symm hx.symm

set_option maxHeartbeats 1000000 in
theorem TimedSamples.prediction_dilate (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R l atTop)
    {a : 𝓞 K} (ha : a ≠ 0) (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R l ν) (r : K) :
    prediction μ r ∘ timedDilate e a =ᵐ[ν]
      weight .liouville a • prediction ν (r / (a : K)) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  let d : K ≃ K :=
    { toFun := fun x => x / (a : K)
      invFun := fun x => x * (a : K)
      left_inv := fun x => div_mul_cancel₀ x ha'
      right_inv := fun x => mul_div_cancel_right₀ x ha' }
  have he (i : K) : timedSign i ∘ timedDilate e a =
      weight .liouville a • timedSign (d i) := rfl
  have hc : weight .liouville a ≠ 0 := by
    intro hz
    have ht := liouville_sign_mul ha
    rw [hz,zero_mul] at ht
    exact zero_ne_one ht
  have hp : MeasurePreserving (timedDilate e a) ν
      ((1:ℝ≥0∞) • μ.restrict (timedSlice e a ha)) := by
    rw [one_smul]
    exact h.dilation hΩ hR ha hν
  have hd := conditional_slice (B := (timedBase K).comap (timedDilate e a))
    (q := 1) (by simp) hp (timedSlice_visible e a ha) d hc rfl he
    (timedBase_le K) timedSign_measurable r (timedSign_integrable μ r)
  obtain ⟨p,hp',heq⟩ := recover_public hν ha
  have hu := omitting_condExp_eq (measurable_timedData K) timedSign_measurable
    (timedBase_dilate_le e a) hp' heq (d r) (timedSign_integrable ν (d r))
  refine hd.trans ?_
  filter_upwards [hu] with x hx
  exact congrArg (fun t : ℝ => weight .liouville a * t) hx

end SarnakK.OrdinaryLaw
