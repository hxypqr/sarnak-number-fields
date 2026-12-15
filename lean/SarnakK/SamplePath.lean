module

public import SarnakK.SelectSample

/-!
# Selecting a path through laws that vary with scale

Each fixed loss tends to zero in mean. At scale n use the largest
prefix of length k ≤ n whose total mean loss is at most 1/k.
The empty prefix is always allowed. The selected samples retain a
large correlation and eventually control each fixed loss.
-/

@[expose] public section
namespace SarnakK
open Filter MeasureTheory Topology

theorem select_path {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    (μ : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (μ n)]
    (v : ∀ n, Y n → ℂ) (l : ℕ → ∀ n, Y n → ℝ) {Good : ∀ n, Y n → Prop}
    (hv : ∀ n, Integrable (v n) (μ n)) (hl : ∀ c n, Integrable (l c n) (μ n))
    (hb : ∀ n, ∀ᵐ y ∂μ n, Good n y ∧ ‖v n y‖ ≤ 1)
    (hn : ∀ c n, ∀ᵐ y ∂μ n, 0 ≤ l c n y)
    (ht : ∀ c, Tendsto (fun n => ∫ y, l c n y ∂μ n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (h : ∀ n, ε ≤ ‖∫ y, v n y ∂μ n‖) :
    ∃ y : ∀ n, Y n, (∀ n, Good n (y n) ∧ ε / 2 ≤ ‖v n (y n)‖) ∧
      ∀ c, Tendsto (fun n => l c n (y n)) atTop (𝓝 0) := by
  classical
  let cost (k n : ℕ) := ∑ c ∈ Finset.range k, ∫ y, l c n y ∂μ n
  have hc (k : ℕ) : Tendsto (cost k) atTop (𝓝 0) := by
    simpa only [cost, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range k) (fun c _ => ht c)
  let A (n : ℕ) := (Finset.range (n+1)).filter fun k => cost k n ≤ 1 / (k : ℝ)
  have hA (n : ℕ) : (A n).Nonempty := by
    refine ⟨0, ?_⟩
    simp [A, cost]
  let r (n : ℕ) := (A n).max' (hA n)
  have hcost (n : ℕ) : cost (r n) n ≤ 1 / (r n : ℝ) :=
    (Finset.mem_filter.mp (Finset.max'_mem (A n) (hA n))).2
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro k
    have hpos : 0 < 1 / ((k+1 : ℕ) : ℝ) := by positivity
    filter_upwards [eventually_ge_atTop (k+1), (tendsto_order.mp (hc (k+1))).2 _ hpos]
      with n hn' hsmall
    have hmem : k+1 ∈ A n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsmall.le⟩
    exact (Nat.le_succ k).trans (Finset.le_max' _ _ hmem)
  let loss (n : ℕ) (y : Y n) := ∑ c ∈ Finset.range (r n), l c n y
  have hpick (n : ℕ) : ∃ y : Y n,
      (Good n y ∧ ∀ c ∈ Finset.range (r n), 0 ≤ l c n y) ∧
      ε / 2 ≤ ‖v n y‖ ∧ loss n y ≤ (4 / ε) * ∫ z, loss n z ∂μ n := by
    have hnon : ∀ᵐ y ∂μ n, ∀ c ∈ Finset.range (r n), 0 ≤ l c n y :=
      (eventually_all_finset _).mpr fun c _ => hn c n
    refine select_sample (μ n) (v n) (loss n) (hv n) ?_
      (Good := fun y => Good n y ∧ ∀ c ∈ Finset.range (r n), 0 ≤ l c n y)
      ?_ ?_ hε (h n)
    · unfold loss
      exact integrable_finsetSum _ fun c _ => hl c n
    · filter_upwards [hb n, hnon] with y hy hy'
      exact ⟨⟨hy.1, hy'⟩, hy.2⟩
    · filter_upwards [hnon] with y hy
      exact Finset.sum_nonneg hy
  choose y hy using hpick
  refine ⟨y, fun n => ⟨(hy n).1.1, (hy n).2.1⟩, ?_⟩
  intro c
  have hreal : Tendsto (fun n => (r n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hinv : Tendsto (fun n => 1 / (r n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hreal
  have hlim := hinv.const_mul (4 / ε)
  rw [mul_zero] at hlim
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hr.eventually (eventually_gt_atTop c), (tendsto_order.mp hlim).2 _ hδ]
    with n hn' hnsmall
  have hmem : c ∈ Finset.range (r n) := Finset.mem_range.mpr hn'
  have hsum : (∫ z, loss n z ∂μ n) = cost (r n) n := by
    unfold loss cost
    exact integral_finsetSum _ fun i _ => hl i n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hy n).1.2 c hmem)]
  calc
    _ ≤ loss n (y n) := Finset.single_le_sum (f := fun i => l i n (y n))
      (hy n).1.2 hmem
    _ ≤ (4 / ε) * ∫ z, loss n z ∂μ n := (hy n).2.2
    _ ≤ (4 / ε) * (1 / (r n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hsum.trans_le (hcost n)) (by positivity)
    _ < δ := hnsmall

end SarnakK
