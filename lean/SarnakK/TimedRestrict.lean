module

public import SarnakK.TimedNull
public import SarnakK.PredictionLaw

/-!
# Restriction to a smaller Jordan window

Over a single ultrafilter every finite law on a larger bounded region
splits as a sum. The two summands live on the corresponding closed
time sets. Their intersection is confined to a null boundary. Since
time is visible in every exterior field, restricting the window leaves
the conditional predictions unchanged there.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped BoundedContinuousFunction NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.unique {l : Filter ℕ} [l.NeBot]
    (h : TimedSamples e Ω R l μ) (h' : TimedSamples e Ω R l ν) : μ = ν := by
  letI := compactOrbit_secondCountable K
  letI := timed_borel K
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun g => tendsto_nhds_unique (h g) (h' g)

theorem TimedSamples.supported (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hR : Tendsto R (U : Filter ℕ) atTop) :
    ∀ᵐ x ∂μ, x.1 ∈ closure Ω := by
  obtain ⟨w,hw,hmem⟩ := timed_limit e Ω hΩ R U hR
  rw [h.unique hw]
  exact hmem

theorem TimedSamples.decompose (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΨ : Bornology.IsBounded Ψ) (hs : Ω ⊆ Ψ) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) {τ : Measure Y} [IsFiniteMeasure τ]
    (hτ : TimedSamples e (Ψ \ Ω) R (U : Filter ℕ) τ) : ν = μ + τ := by
  letI := timed_borel K
  apply hν.unique
  intro g
  rw [integral_add_measure (BoundedContinuousFunction.integrable μ g)
    (BoundedContinuousFunction.integrable τ g)]
  refine ((h g).add (hτ g)).congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
  have hu : region e Ω (R j) ∪ region e (Ψ \ Ω) (R j) = region e Ψ (R j) := by
    ext n
    rw [Finset.mem_union,mem_region e Ω (hΨ.subset hs) hj,
      mem_region e _ (hΨ.subset Set.sdiff_subset) hj,mem_region e Ψ hΨ hj,Set.mem_sdiff]
    exact ⟨fun hn => hn.elim (fun a => hs a) And.left,
      fun a => or_iff_not_imp_left.mpr fun b => ⟨a,b⟩⟩
  have hd : Disjoint (region e Ω (R j)) (region e (Ψ \ Ω) (R j)) := by
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    exact ((mem_region e _ (hΨ.subset Set.sdiff_subset) hj n).mp hn').2
      ((mem_region e Ω (hΨ.subset hs) hj n).mp hn)
  rw [← add_div,← Finset.sum_union hd,hu]

theorem TimedSamples.restrict (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΨ : Bornology.IsBounded Ψ) (hs : Ω ⊆ Ψ) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) :
    ν.restrict {x | x.1 ∈ closure Ω} = μ := by
  obtain ⟨w,hw,hw'⟩ := timed_limit e (Ψ \ Ω) (hΨ.subset Set.sdiff_subset) R U hR
  let τ : Measure Y := w
  have hc : IsCompact (frontier Ω) :=
    (hΨ.subset hs).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hnull : ∀ᵐ x ∂τ, x.1 ∉ frontier Ω := by
    apply ae_iff.mpr
    simpa only [not_not] using hw.null_time hR hc hb
  have hz : τ {x | x.1 ∈ closure Ω} = 0 := by
    suffices ht : ∀ᵐ x ∂τ, x.1 ∉ closure Ω by
      simpa only [not_not] using ae_iff.mp ht
    filter_upwards [hw',hnull] with x hx hx'
    intro hx₀
    apply hx'
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hx₀,closure_mono (show Ψ \ Ω ⊆ Ωᶜ from fun _ hy => hy.2) hx⟩
  have hself : μ.restrict {x | x.1 ∈ closure Ω} = μ :=
    Measure.restrict_eq_self_of_ae_mem (h.supported (hΨ.subset hs) hR)
  have hzero : (w : Measure Y).restrict {x | x.1 ∈ closure Ω} = 0 :=
    Measure.restrict_eq_zero.mpr hz
  rw [h.decompose hΨ hs hR hν hw, Measure.restrict_add, hself, hzero, add_zero]

theorem TimedSamples.predict_restrict (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΨ : Bornology.IsBounded Ψ) (hs : Ω ⊆ Ψ) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (r : K) :
    prediction ν r =ᵐ[μ] prediction μ r := by
  let A : Set Y := {x | x.1 ∈ closure Ω}
  have htime := (timedData_visible K).fst
  have hA : MeasurableSet[timedBase K] A :=
    htime (isClosed_closure (s := Ω)).measurableSet
  have hd := omitting_le (timedBase_le K) timedSign_measurable r
  have ha : MeasurableSet[omitting (timedBase K) timedSign r] A :=
    (show timedBase K ≤ omitting (timedBase K) timedSign r from le_sup_left) A hA
  have hf : Integrable (prediction ν r) ν := integrable_condExp
  have hi := timedSign_integrable ν r
  rw [← h.restrict hΨ hs hb hR hν]
  refine ae_eq_condExp_of_forall_setIntegral_eq hd hi.restrict
    (fun _ _ _ => hf.restrict.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs' _
  unfold prediction
  rw [Measure.restrict_restrict (hd s hs'), setIntegral_condExp hd hi (hs'.inter ha)]

end SarnakK.OrdinaryLaw
