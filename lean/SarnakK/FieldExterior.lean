module

public import SarnakK.PrimeRecovery

/-!
# Exterior measurability at every field index

For i = a/b work on the image of the given Jordan window under b.
The numerator is an integral shift on that window. Pull its exterior
representative back from the divisibility slice to the original law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter Topology ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def FieldExterior (μ : Measure Y) : Prop :=
  ∀ (E : Finset K) (i : K), AEStronglyMeasurable[finiteExterior E] (prediction μ i) μ

theorem exterior_pull_dilate (e : Coordinates K) (E : Finset K)
    {b : 𝓞 K} (hb : b ≠ 0) :
    (finiteExterior (E.image (fun i => i * (b : K)))).comap (timedDilate e b) ≤
      finiteExterior E := by
  have hb' : (b : K) ≠ 0 := by exact_mod_cast hb
  unfold finiteExterior
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le ((timedBase_dilate_le e b).trans le_sup_left) (iSup_le fun r => ?_)
  rw [MeasurableSpace.comap_comp]
  have hr : r.val / (b : K) ∉ E := fun hx =>
    r.property (Finset.mem_image.mpr ⟨_,hx,div_mul_cancel₀ _ hb'⟩)
  have hm : Measurable[finiteExterior E] (timedSign r.val ∘ timedDilate e b) :=
    (measurable_const (a := weight .liouville b)).mul (outside_visible hr)
  exact hm.comap_le

set_option maxHeartbeats 1200000 in
theorem exterior_clear_denominator {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : TimedSamples e Ω R l ν) (hΩ : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (hR : Tendsto R l atTop)
    (hv : FiniteApprox ν) (a : 𝓞 K) {b : 𝓞 K} (hb : b ≠ 0)
    (hμ : TimedSamples e ((timeMul e b) ⁻¹' Ω) R l μ) (E : Finset K) :
    AEStronglyMeasurable[finiteExterior E] (prediction μ ((a : K) / b)) μ := by
  have hd := h.dilation hΩ hR hb hμ
  have hi := h.prediction_outside hΩ hbd hR hv (E.image (fun i => i * (b : K))) a
  have hh : AEStronglyMeasurable[finiteExterior E]
      (prediction ν (a : K) ∘ timedDilate e b) μ := by
    refine ⟨hi.mk _ ∘ timedDilate e b, hi.stronglyMeasurable_mk.comp_measurable
      (Measurable.of_comap_le (exterior_pull_dilate e E hb)), ?_⟩
    exact hd.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hi.ae_eq_mk)
  have he := h.prediction_dilate hΩ hR hb hμ (a : K)
  have hc : AEStronglyMeasurable[finiteExterior E] (fun _ : Y => weight .liouville b) μ :=
    aestronglyMeasurable_const
  refine (hc.mul hh).congr ?_
  filter_upwards [he] with x hx
  change weight .liouville b * (prediction ν (a : K) ∘ timedDilate e b) x = _
  rw [hx, Pi.smul_apply, smul_eq_mul, ← mul_assoc, liouville_sign_mul hb, one_mul]

set_option maxHeartbeats 1200000 in
theorem TimedSamples.field_exterior {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {U : Ultrafilter ℕ} {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ) (hΩ : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (hR : Tendsto R atTop atTop)
    (hu : (U : Filter ℕ) ≤ atTop) (hp : Hecke.PrimeWindows K) : FieldExterior μ := by
  intro E i
  obtain ⟨a,b,hb,rfl⟩ := fraction i
  let T := timeMulEquiv e hb
  let Ψ := T.symm ⁻¹' Ω
  have hΨ : Bornology.IsBounded Ψ := by
    refine (hΩ.isCompact_closure.image T.continuous).isBounded.subset ?_
    intro x hx
    exact ⟨T.symm x, subset_closure hx, T.apply_symm_apply x⟩
  have hn : volume (frontier Ψ) = 0 := by
    change volume (frontier (T.symm.toHomeomorph ⁻¹' Ω)) = 0
    rw [← T.symm.toHomeomorph.preimage_frontier]
    change volume (T.symm ⁻¹' frontier Ω) = 0
    rw [Measure.addHaar_preimage_continuousLinearEquiv volume T.symm,hbd,mul_zero]
  have hw : (timeMul e b) ⁻¹' Ψ = Ω := by
    ext x
    change T.symm (T x) ∈ Ω ↔ x ∈ Ω
    rw [T.symm_apply_apply]
  obtain ⟨ν,hν,_⟩ := timed_limit e Ψ hΨ R U (hR.mono_left hu)
  have hv := Hecke.finite_origin_of_prime_windows hp e hΨ hn hR hu hν
  exact exterior_clear_denominator hν hΨ hn (hR.mono_left hu) hv a hb (by rwa [hw]) E

end SarnakK.OrdinaryLaw
