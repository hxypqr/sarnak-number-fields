module

public import SarnakK.TimedStationarity
public import SarnakK.TimeMultiplication
public import SarnakK.OrbitQuotient

/-!
# Dilation identifies the law on the inverse window with a visible slice

The normalization here is the reciprocal of the dilation volume. Thus
the image measure is the restriction to the multiples of the multiplier.
The ideal norm factor enters only on passing to the harmonic density.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def timedDilate (e : Coordinates K) (a : 𝓞 K) (x : Y) : Y :=
  (timeMul e a x.1,dilateState e a x.2)

theorem continuous_timedDilate (e : Coordinates K) (a : 𝓞 K) :
    Continuous (timedDilate e a) :=
  ((timeMul e a).continuous.comp continuous_fst).prodMk
    ((continuous_dilateState e a).comp continuous_snd)

theorem timedState_mul (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (R : ℝ) (n : 𝓞 K) :
    timedState e R (a*n) = timedDilate e a (timedState e R n) :=
  Prod.ext (pt_mul e a n R) (state_mul e ha n)

theorem timedDilate_mul (e : Coordinates K) (a b : 𝓞 K) (x : Y) :
    timedDilate e a (timedDilate e b x) = timedDilate e (a*b) x :=
  Prod.ext (timeMul_mul e a b x.1).symm (dilateState_mul e a b x.2).symm

theorem timedDilate_shift (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) (i : 𝓞 K) (x : Y) :
    timedDilate e a (timedShift e i x) = timedShift e (a*i) (timedDilate e a x) :=
  Prod.ext rfl (dilateState_shiftState e ha i x.2)

def timedSlice (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) : Set Y :=
  {x | dividesState e a ha x.2 = 1}

theorem timedSlice_measurable (e : Coordinates K) (a : 𝓞 K) (ha : a ≠ 0) :
    MeasurableSet (timedSlice e a ha) := by
  letI := timed_borel K
  exact (isClosed_eq ((continuous_dividesState e a ha).comp continuous_snd)
    (continuous_const (y := (1:ℝ)))).measurableSet

theorem timed_dilation_sum (e : Coordinates K) (Ω : Set V) (hΩ : Bornology.IsBounded Ω)
    {a : 𝓞 K} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R) (g : Y → ℝ) :
    (∑ m ∈ region e ((timeMul e a) ⁻¹' Ω) R, g (timedDilate e a (timedState e R m))) =
    ∑ n ∈ region e Ω R, dividesState e a ha (state e n) * g (timedState e R n) := by
  have hmem (m : 𝓞 K) :
      m ∈ region e ((timeMul e a) ⁻¹' Ω) R ↔ a*m ∈ region e Ω R := by
    rw [mem_region e _ (timeMul_preimage_bounded e ha hΩ) hR,mem_region e Ω hΩ hR]
    change timeMul e a (pt e R m) ∈ Ω ↔ pt e R (a*m) ∈ Ω
    rw [pt_mul]
  simp only [dividesState_state,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => a*m) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨(hmem m).mp hm,dvd_mul_right a m⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ ha h
  · intro n hn
    obtain ⟨h,m,rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨m,(hmem m).mpr h,rfl⟩
  · intro m _
    rw [timedState_mul e ha]

theorem TimedSamples.dilation {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : TimedSamples e Ω R l μ) (hΩ : Bornology.IsBounded Ω)
    (hR : Tendsto R l atTop) {a : 𝓞 K} (ha : a ≠ 0)
    (hν : TimedSamples e ((timeMul e a) ⁻¹' Ω) R l ν) :
    MeasurePreserving (timedDilate e a) ν (μ.restrict (timedSlice e a ha)) := by
  letI := compactOrbit_secondCountable K
  letI := timed_borel K
  have hc := continuous_timedDilate e a
  refine ⟨hc.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hc.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    ← integral_indicator (timedSlice_measurable e a ha)]
  let w : CompactOrbit K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨dividesState e a ha,continuous_dividesState e a ha⟩
  let f : Y →ᵇ ℝ := w.compContinuous ⟨Prod.snd,continuous_snd⟩ * g
  have he : (timedSlice e a ha).indicator (fun x => g x) = ⇑f := by
    funext x
    change (timedSlice e a ha).indicator (fun y => g y) x =
      dividesState e a ha x.2 * g x
    by_cases hx : x ∈ timedSlice e a ha
    · rw [Set.indicator_of_mem hx,show dividesState e a ha x.2 = 1 from hx,one_mul]
    · have hz : dividesState e a ha x.2 = 0 := by
        have hh : dividesState e a ha x.2 ≠ 1 := hx
        unfold dividesState at hh ⊢
        split
        · rename_i hhit
          exact (hh (ite_eq_left hhit)).elim
        · rfl
      rw [Set.indicator_of_notMem hx,hz,zero_mul]
  rw [he]
  have ht := hν (g.compContinuous ⟨timedDilate e a,hc⟩)
  refine tendsto_nhds_unique ?_ (h f)
  refine ht.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
  exact congrArg (fun u : ℝ => u / (R j) ^ dK) (timed_dilation_sum e Ω hΩ ha hj g)

end SarnakK.OrdinaryLaw
