module

public import SarnakK.Geometry

/-!
# Counting lattice points in a bounded Jordan region at real scales
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Metric MeasureTheory Bornology
open scoped Classical Topology ENNReal

variable {G : Type} [AddCommGroup G] {D : ℕ}
  (e : G ≃+ (Fin D → ℤ)) {Ω : Set (Fin D → ℝ)} {R r : ℝ}

/-- Nearest-integer rounding hits the closure of a lattice cell. -/
theorem nearest_cell (hR : 0 < R) (x : Fin D → ℝ) :
    ∃ n : G, dist x (pt e R n) ≤ (1/R)/2 := by
  refine ⟨e.symm (fun i => ⌊x i * R + 1/2⌋),?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,pt,e.apply_symm_apply]
  nth_rw 1 [← mul_div_cancel_right₀ (x i) hR.ne']
  rw [← sub_div,abs_div,abs_of_pos hR,div_right_comm,div_le_div_iff_of_pos_right hR]
  exact abs_le.mpr ⟨by linarith [Int.floor_le (x i * R + 1/2)],
    by linarith [Int.lt_floor_add_one (x i * R + 1/2)]⟩

private theorem cover_jordan (hΩ : IsBounded Ω) (hR : 0 < R) (hr : 1/R < r) :
    volume.real Ω ≤ ((region e Ω R).card : ℝ) / R^D +
      volume.real (thickening r (frontier Ω)) := by
  let C (n : G) := closedBall (pt e R n) ((1/R)/2)
  let S := region e Ω R
  let B := ⋃ n ∈ S, C n
  let U := thickening r (frontier Ω)
  have hv : 0 < 1/R := by positivity
  have hb : IsBounded B := by
    apply (show IsBounded (thickening r Ω) from hΩ.thickening).subset
    intro x hx
    obtain ⟨n,hn,hx⟩ := Set.mem_iUnion₂.mp hx
    exact mem_thickening_iff.mpr ⟨_,(mem_region e Ω hΩ hR n).mp hn,
      (mem_closedBall.mp hx).trans_lt ((half_lt_self hv).trans hr)⟩
  have hu : IsBounded U := (hΩ.closure.subset frontier_subset_closure).thickening
  have hsub : Ω ⊆ B ∪ U := by
    intro x hx
    obtain ⟨n,hn⟩ := nearest_cell e hR x
    by_cases h : pt e R n ∈ Ω
    · exact Or.inl (Set.mem_iUnion₂.mpr
        ⟨n,(mem_region e Ω hΩ hR n).mpr h,mem_closedBall.mpr hn⟩)
    have hc : pt e R n ∈ Ωᶜ := h
    obtain ⟨y,hy,hy'⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (Set.nonempty_compl.mp ⟨_,hc⟩)
    right
    exact mem_thickening_iff.mpr ⟨y,hy,hy' ▸
      (infDist_le_dist_of_mem hc).trans_lt (hn.trans_lt ((half_lt_self hv).trans hr))⟩
  refine (measureReal_mono hsub (hb.union hu).measure_lt_top.ne).trans
    ((measureReal_union_le B U).trans (add_le_add_left ?_ _))
  refine (measureReal_biUnion_finset_le S C).trans_eq ?_
  have hc (n : G) : volume.real (C n) = (1/R)^D := by
    unfold C
    rw [measureReal_def,Real.volume_pi_closedBall _ (by positivity),
      Fintype.card_fin,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ENNReal.toReal_ofReal (by positivity)]
  simp only [hc,Finset.sum_const,nsmul_eq_mul,S]
  rw [one_div,inv_pow,div_eq_mul_inv]

private theorem pack_jordan (hΩ : IsBounded Ω) (hR : 0 < R) (hr : 1/R < r) :
    ((region e Ω R).card : ℝ) / R^D ≤
      volume.real Ω + volume.real (thickening r (frontier Ω)) := by
  let U := thickening r (frontier Ω)
  have hu : IsBounded U := (hΩ.closure.subset frontier_subset_closure).thickening
  refine le_trans ((div_le_iff₀ (pow_pos hR _)).mpr
    (pack_count e hR _ (hΩ.union hu) ?_)) (measureReal_union_le _ _)
  intro n hn z hz
  by_cases h : z ∈ Ω
  · exact Or.inl h
  have hx : pt e R n ∈ Ω := (mem_region e Ω hΩ hR n).mp hn
  have hc : z ∈ Ωᶜ := h
  obtain ⟨y,hy,hy'⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
    (Set.nonempty_compl.mp ⟨_,hc⟩)
  right
  refine mem_thickening_iff.mpr ⟨y,hy,(dist_triangle _ (pt e R n) _).trans_lt ?_⟩
  have h₁ : dist z (pt e R n) < (1/R)/2 := mem_ball.mp hz
  have h₂ : dist (pt e R n) y ≤ dist z (pt e R n) :=
    hy'.symm.le.trans ((infDist_le_dist_of_mem hc).trans_eq (dist_comm _ _))
  linarith

/-- Covolume one for an arbitrary Jordan region, without assuming
positive volume or Borel measurability of its chosen boundary points. -/
theorem region_card_asymptotic (hΩ : IsBounded Ω) (hbd : volume (frontier Ω) = 0) :
    Tendsto (fun R : ℝ => ((region e Ω R).card : ℝ) / R^D) atTop (𝓝 (volume.real Ω)) := by
  have hb : IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  have ht := tendsto_measure_thickening_of_isClosed (μ := volume) (s := frontier Ω)
    ⟨1,zero_lt_one,hb.thickening.measure_lt_top.ne⟩ isClosed_frontier
  rw [hbd] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      volume (thickening r (frontier Ω)) < ENNReal.ofReal (ε/2) :=
    eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (half_pos hε))))
  obtain ⟨r,hr,hsmall⟩ := hs.exists
  have hsmall' : volume.real (thickening r (frontier Ω)) ≤ ε/2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hsmall.le
  filter_upwards [eventually_gt_atTop (1/r),eventually_gt_atTop (0:ℝ)] with R hbig hR
  have h : 1/R < r := by
    rw [div_lt_iff₀ hR,mul_comm]
    exact (div_lt_iff₀ hr).mp hbig
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [cover_jordan e hΩ hR h,pack_jordan e hΩ hR h,hsmall',hε]

end SarnakK
