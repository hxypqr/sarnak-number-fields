module

public import SarnakK.TimedMoment

/-!
# Conditioning outside a finite set of field sites

Keep time and all residue coordinates. All signs at sites in the
forbidden set are removed simultaneously. The approximation hypothesis
only concerns the origin. Stationarity transports it to each integral
site, with every forbidden site translated by the same vector.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter Topology ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

abbrev finiteExterior (E : Finset K) : MeasurableSpace Y :=
  timedBase K ⊔ ⨆ r : {r : K // r ∉ E}, (borel ℝ).comap (timedSign r.val)

theorem finiteExterior_le (E : Finset K) :
    finiteExterior E ≤ (inferInstance : MeasurableSpace Y) :=
  sup_le (timedBase_le K) (iSup_le fun r => (timedSign_measurable r.val).comap_le)

theorem outside_visible {E : Finset K} {j : K} (hj : j ∉ E) :
    Measurable[finiteExterior E] (timedSign j) := by
  apply Measurable.of_comap_le
  exact le_sup_of_le_right (le_iSup (fun r : {r : K // r ∉ E} =>
    (borel ℝ).comap (timedSign r.val)) ⟨j,hj⟩)

theorem finiteExterior_site {E : Finset K} {i : K} (hi : i ∈ E) :
    finiteExterior E ≤ omitting (timedBase K) timedSign i := by
  refine sup_le le_sup_left (iSup_le fun r => ?_)
  have hne : r.val ≠ i := fun he => r.property (he.symm ▸ hi)
  exact (other_measurable (B := timedBase K) (U := timedSign) hne).comap_le

theorem finiteExterior_singleton (i : K) :
    finiteExterior {i} = omitting (timedBase K) timedSign i := by
  refine le_antisymm (finiteExterior_site (Finset.mem_singleton_self i))
    (sup_le le_sup_left (iSup_le fun r => ?_))
  exact (outside_visible (E := {i}) (j := r.val)
    (fun h => r.property (Finset.mem_singleton.mp h))).comap_le

def FiniteApprox (μ : Measure Y) : Prop :=
  ∀ E : Finset K, ExteriorProducts.Approx μ (finiteExterior E) (prediction μ 0)

theorem FiniteApprox.single {μ : Measure Y} (h : FiniteApprox μ) : TimedApprox μ := by
  intro r _
  simpa only [finiteExterior_singleton] using h {r}

theorem exterior_pull_shift (e : Coordinates K) (E : Finset K) (i : 𝓞 K) :
    (finiteExterior (E.image (fun x => x - (i : K)))).comap (timedShift e i) ≤
      finiteExterior E := by
  unfold finiteExterior
  rw [MeasurableSpace.comap_sup, timedBase_shift, MeasurableSpace.comap_iSup]
  refine sup_le le_sup_left (iSup_le fun r => ?_)
  rw [MeasurableSpace.comap_comp]
  have h : r.val + (i : K) ∉ E := fun hx =>
    r.property (Finset.mem_image.mpr ⟨_,hx,add_sub_cancel_right _ _⟩)
  exact (outside_visible h).comap_le

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem TimedSamples.prediction_outside (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (ha : FiniteApprox μ) (E : Finset K) (i : 𝓞 K) :
    AEStronglyMeasurable[finiteExterior E] (prediction μ (i : K)) μ := by
  have hp := pull_approx (h.stationary hΩ hb hR i) (ha (E.image (fun x => x - (i : K))))
  have hv := (ExteriorProducts.visible_of_approx hp).mono (exterior_pull_shift e E i)
  have he := h.prediction_shift hΩ hb hR i 0
  rw [zero_add] at he
  exact hv.congr he

/-- Deleting finitely many extra sites does not change the conditional
expectation, provided the site being predicted is also deleted. -/
theorem TimedSamples.prediction_delete (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (ha : FiniteApprox μ) {E : Finset K}
    (i : 𝓞 K) (hi : (i : K) ∈ E) :
    prediction μ (i : K) =ᵐ[μ] μ[timedSign (i : K) | finiteExterior E] := by
  have hf : Integrable (prediction μ (i : K)) μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (finiteExterior_le E) (timedSign_integrable μ _)
    (fun _ _ _ => hf.integrableOn) ?_ (h.prediction_outside hΩ hb hR ha E i)
  intro s hs _
  exact setIntegral_condExp (omitting_le (timedBase_le K) timedSign_measurable _)
    (timedSign_integrable μ _) (finiteExterior_site hi s hs)

end SarnakK.OrdinaryLaw
