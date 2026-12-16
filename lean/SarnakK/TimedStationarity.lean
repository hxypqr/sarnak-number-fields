module

public import SarnakK.TimedLimit

/-!
# Translation leaves the limiting time unchanged

The state is translated exactly. Its time changes by a fixed vector
divided by the dilation scale. Uniform continuity on a compact
neighbourhood of the time window controls this discrepancy for a joint
continuous test without decomposing it into products.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory TopologicalSpace Metric
open scoped BoundedContinuousFunction NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def timedShift (e : Coordinates K) (i : 𝓞 K) (x : Y) : Y :=
  (x.1,shiftState e i x.2)

theorem continuous_timedShift (e : Coordinates K) (i : 𝓞 K) :
    Continuous (timedShift e i) :=
  continuous_fst.prodMk ((continuous_shiftState e i).comp continuous_snd)

private theorem time_motion (e : Coordinates K) (Ω : Set V) (hΩ : Bornology.IsBounded Ω)
    (g : Y →ᵇ ℝ) (i : 𝓞 K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ n ∈ region e Ω R,
      |g (timedShift e i (timedState e R n)) - g (timedState e R (n+i))| ≤ η := by
  letI := compactOrbit_secondCountable K
  letI : MetricSpace (CompactOrbit K) := TopologicalSpace.metrizableSpaceMetric (CompactOrbit K)
  let S := closure (thickening 1 Ω)
  have hS : IsCompact S := (show Bornology.IsBounded (thickening 1 Ω)
    from hΩ.thickening).isCompact_closure
  have hfull : IsCompact (S ×ˢ (Set.univ : Set (CompactOrbit K))) := hS.prod isCompact_univ
  obtain ⟨δ,hδ,hc⟩ := uniformContinuousOn_iff.mp
    (hfull.uniformContinuousOn_of_continuous g.continuous.continuousOn) η hη
  let L := ‖fun j => (e i j : ℝ)‖
  have hr : Tendsto (fun R : ℝ => L / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hr.eventually (gt_mem_nhds (lt_min zero_lt_one hδ))] with R hR h
  intro n hn
  have hp := (mem_region e Ω hΩ hR n).mp hn
  have hd : dist (pt e R n) (pt e R (n+i)) < min 1 δ := by
    rw [time_dist e hR]
    exact h
  have h₁ : pt e R n ∈ S := subset_closure (mem_thickening_iff.mpr
    ⟨pt e R n,hp,by rw [dist_self]; norm_num⟩)
  have h₂ : pt e R (n+i) ∈ S := subset_closure (mem_thickening_iff.mpr
    ⟨pt e R n,hp,by rw [dist_comm]; exact (lt_min_iff.mp hd).1⟩)
  have hst : timedShift e i (timedState e R n) = (pt e R n,state e (n+i)) := by
    rw [state_add]
    rfl
  rw [hst,← Real.dist_eq]
  refine (hc (pt e R n,state e (n+i)) ⟨h₁,Set.mem_univ _⟩
    (pt e R (n+i),state e (n+i)) ⟨h₂,Set.mem_univ _⟩ ?_).le
  rw [Prod.dist_eq]
  exact max_lt (lt_min_iff.mp hd).2 (by simpa using hδ)

theorem timed_shift_error (e : Coordinates K) (Ω : Set V) (hΩ : Bornology.IsBounded Ω)
    (hb : volume (frontier Ω) = 0) (i : 𝓞 K) (g : Y →ᵇ ℝ) :
    Tendsto (fun R =>
      (∑ n ∈ region e Ω R, g (timedShift e i (timedState e R n))) / R ^ dK -
      (∑ n ∈ region e Ω R, g (timedState e R n)) / R ^ dK) atTop (𝓝 0) := by
  obtain ⟨C,hC,hcard⟩ := region_card_bound e Ω hΩ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 3 / C
  have hη : 0 < η := by unfold η; positivity
  have h₀ := time_shift_uniform e Ω hΩ hb (a := fun _ => 1) (A := 1)
    zero_lt_one (fun _ => by simp) uniformContinuous_const i (by positivity : 0 < ‖g‖ + 1)
    (by positivity : 0 < ε / 3)
  filter_upwards [time_motion e Ω hΩ g i hη,hcard,h₀,eventually_gt_atTop (0 : ℝ)]
    with R hm hn ht hR
  let S := region e Ω R
  let u (n : 𝓞 K) := g (timedState e R n)
  have hbnd (n : 𝓞 K) : |u n| ≤ ‖g‖ + 1 := by
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have hv := ht u hbnd
  simp only [timeAverage,one_mul] at hv
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (abs_sub_le _ ((∑ n ∈ S, u (n+i)) / R ^ dK) _) ?_
  refine lt_of_le_of_lt (b := ε / 3 + ε / 3) (add_le_add ?_ hv) (by linarith)
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hR _), div_le_iff₀ (pow_pos hR _)]
  change |(∑ n ∈ S, g (timedShift e i (timedState e R n))) - ∑ n ∈ S, u (n+i)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ S, η := Finset.sum_le_sum hm
    _ = (S.card : ℝ) * η := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ C * R ^ dK * η := mul_le_mul_of_nonneg_right hn hη.le
    _ = ε / 3 * R ^ dK := by unfold η; field_simp

theorem TimedSamples.stationary {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R l μ) (hΩ : Bornology.IsBounded Ω)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R l atTop) (i : 𝓞 K) :
    MeasurePreserving (timedShift e i) μ μ := by
  letI := compactOrbit_secondCountable K
  letI := timed_borel K
  have hc := continuous_timedShift e i
  refine ⟨hc.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hc.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have ht := h (g.compContinuous ⟨timedShift e i,hc⟩)
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht.sub (h g))
    ((timed_shift_error e Ω hΩ hb i g).comp hR))

end SarnakK.OrdinaryLaw
