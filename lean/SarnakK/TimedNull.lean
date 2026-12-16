module

public import SarnakK.TimedLimit

/-!
# Null time sets for the joint empirical law

A continuous cutoff on a small tube majorizes the indicator of a
compact null set. Disjoint lattice cells give the required bound
uniformly in the other coordinates of the sampled process.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Metric MeasureTheory Topology
open scoped BoundedContinuousFunction NumberField Classical ENNReal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

private theorem time_cutoff {S : Set V} (hs : IsClosed S) {r : ℝ} (hr : 0 < r) :
    ∃ f : V →ᵇ ℝ, (∀ t ∈ S, f t = 1) ∧ (∀ t ∉ thickening r S, f t = 0) ∧
      ∀ t, f t ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : Disjoint (thickening r S)ᶜ S := Set.disjoint_left.mpr
    fun _ ht hx => ht (self_subset_thickening hr S hx)
  obtain ⟨g,hg,hs',hb⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_thickening.isClosed_compl hs hd
  have hdist (x y : V) : dist (g x) (g y) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [(hb x).1,(hb x).2,(hb y).1,(hb y).2]
  exact ⟨BoundedContinuousFunction.mkOfBound g 1 hdist,
    fun _ h => hs' h, fun _ h => hg h, hb⟩

private theorem time_cell_bound (e : Coordinates K) (Ω S : Set V)
    (hs : Bornology.IsBounded S) (f : V → ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∉ thickening (r/2) S, f t = 0) (hb : ∀ t, f t ≤ 1)
    {R : ℝ} (hR : 0 < R) (hbig : 1/r < R) :
    (∑ n ∈ region e Ω R, f (pt e R n)) / R ^ dK ≤ volume.real (thickening r S) := by
  let T := (region e Ω R).filter fun n => pt e R n ∈ thickening (r/2) S
  have ht : ∀ n ∈ T, cell e R n ⊆ thickening r S := by
    intro n hn z hz
    obtain ⟨x,hx,hd⟩ := mem_thickening_iff.mp (Finset.mem_filter.mp hn).2
    have h₁ : dist z (pt e R n) < (1/R)/2 := mem_ball.mp hz
    have h₂ : 1/R < r := by
      rw [div_lt_iff₀ hR,mul_comm]
      exact (div_lt_iff₀ hr).mp hbig
    exact mem_thickening_iff.mpr ⟨x,hx,(dist_triangle _ (pt e R n) _).trans_lt (by linarith)⟩
  rw [div_le_iff₀ (pow_pos hR _)]
  refine le_trans ?_ (pack_count e hR T (show Bornology.IsBounded (thickening r S) from
    hs.thickening) ht)
  have he : (∑ n ∈ T, f (pt e R n)) = ∑ n ∈ region e Ω R, f (pt e R n) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn h => hf _ ?_
    exact fun hx => h (Finset.mem_filter.mpr ⟨hn,hx⟩)
  rw [← he]
  exact (Finset.sum_le_sum (s := T) (fun n _ => hb (pt e R n))).trans_eq (by simp)

set_option maxHeartbeats 800000 in
theorem TimedSamples.null_time {e : Coordinates K} {Ω : Set V} {R : ℕ → ℝ}
    {l : Filter ℕ} [l.NeBot] {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R l μ) (hR : Tendsto R l atTop)
    {S : Set V} (hs : IsCompact S) (hz : volume S = 0) :
    μ {x | x.1 ∈ S} = 0 := by
  letI := timed_borel K
  let A : Set Y := {x | x.1 ∈ S}
  have hA : MeasurableSet A := hs.measurableSet.preimage measurable_fst
  by_contra hne
  have hpos : 0 < μ.real A := ENNReal.toReal_pos hne (measure_ne_top μ A)
  have ht := tendsto_measure_thickening_of_isClosed (μ := volume) (s := S)
    ⟨1, zero_lt_one, hs.isBounded.thickening.measure_lt_top.ne⟩ hs.isClosed
  rw [hz] at ht
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      volume (thickening r S) < ENNReal.ofReal (μ.real A / 2) :=
    eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (half_pos hpos))))
  obtain ⟨r,hr,hsmall⟩ := he.exists
  obtain ⟨f,hf,hf',hb⟩ := time_cutoff (K := K) hs.isClosed (half_pos hr)
  let g : Y →ᵇ ℝ := f.compContinuous ⟨Prod.fst,continuous_fst⟩
  have hi : Integrable g μ := (integrable_const (μ := μ) (1:ℝ)).mono'
    g.continuous.measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
      change ‖f x.1‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x.1).1]
      exact (hb x.1).2)
  have hl : μ.real A ≤ ∫ x, g x ∂μ := by
    calc
      _ = ∫ x, A.indicator (fun _ => (1:ℝ)) x ∂μ := by
        rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ _ := by
        apply integral_mono ((integrable_const _).indicator hA) hi
        intro x
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          exact (hf x.1 hx).ge
        · rw [Set.indicator_of_notMem hx]
          exact (hb x.1).1
  have hu : (∫ x, g x ∂μ) ≤ volume.real (thickening r S) := by
    apply le_of_tendsto (h g)
    filter_upwards [hR.eventually (eventually_gt_atTop 0),
      hR.eventually (eventually_gt_atTop (1/r))] with j hj hj'
    exact time_cell_bound e Ω S hs.isBounded f hr hf' (fun t => (hb t).2) hj hj'
  have hb' : volume.real (thickening r S) ≤ μ.real A / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hpos).le hsmall.le
  exact (half_lt_self hpos).not_ge (hl.trans (hu.trans hb'))

end SarnakK.OrdinaryLaw
