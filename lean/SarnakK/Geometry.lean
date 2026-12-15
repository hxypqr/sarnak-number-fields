module

public import Mathlib

/-!
# Lattice points in real dilates of bounded Jordan sets

Pack pairwise disjoint sup-norm balls of radius 1/(2R) around the sampled
points. A translate can lose points only inside a shrinking neighbourhood
of the frontier, so no regularity of the boundary beyond nullity is needed.
-/

noncomputable section
@[expose] public section

namespace SarnakK

open Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal

variable {G : Type} [AddCommGroup G] {D : ℕ}
variable (e : G ≃+ (Fin D → ℤ)) (Ω : Set (Fin D → ℝ))

def pt (R : ℝ) (n : G) : Fin D → ℝ := fun j => (e n j : ℝ) / R

def cell (R : ℝ) (n : G) : Set (Fin D → ℝ) :=
  ball (pt e R n) ((1 / R) / 2)

private lemma cell_disjoint {R : ℝ} (hR : 0 < R) {n m : G} (hnm : n ≠ m) :
    Disjoint (cell e R n) (cell e R m) := by
  refine Set.disjoint_left.mpr fun z hn hm => hnm (e.injective ?_)
  have hd : dist (pt e R n) (pt e R m) < 1 / R := by
    have h₁ : dist z (pt e R n) < (1 / R) / 2 := mem_ball.mp hn
    have h₂ : dist z (pt e R m) < (1 / R) / 2 := mem_ball.mp hm
    rw [dist_comm] at h₁
    exact (dist_triangle _ z _).trans_lt (by linarith)
  funext j
  have hj := (dist_le_pi_dist (pt e R n) (pt e R m) j).trans_lt hd
  simp only [Real.dist_eq, pt, ← sub_div, abs_div, abs_of_pos hR,
    div_lt_div_iff_of_pos_right hR] at hj
  have hz : |e n j - e m j| < (1 : ℤ) := by exact_mod_cast hj
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
  omega

private lemma cell_volume {R : ℝ} (hR : 0 < R) (n : G) :
    volume (cell e R n) = ENNReal.ofReal ((1 / R) ^ D) := by
  unfold cell
  rw [Real.volume_pi_ball _ (by positivity), Fintype.card_fin, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma finite_region (hΩ : IsBounded Ω) {R : ℝ} (hR : 0 < R) :
    {n : G | pt e R n ∈ Ω}.Finite := by
  let U := thickening ((1 / R) / 2) Ω
  have hU : IsBounded U := hΩ.thickening
  refine (Measure.finite_const_le_meas_of_disjoint_iUnion volume
    (ε := ENNReal.ofReal ((1 / R) ^ D)) (by positivity)
    (As := fun n => cell e R n ∩ U) (fun n => ?_) (fun _ _ h => ?_) ?_).subset
    (fun n hn => ?_)
  · exact measurableSet_ball.inter isOpen_thickening.measurableSet
  · exact ((cell_disjoint e hR h).inter_right U).inter_left U
  · exact measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right)
      hU.measure_lt_top.ne
  · have hi : cell e R n ⊆ U := fun z hz =>
      mem_thickening_iff.mpr ⟨pt e R n, hn, mem_ball.mp hz⟩
    change ENNReal.ofReal ((1 / R) ^ D) ≤ volume (cell e R n ∩ U)
    rw [Set.inter_eq_self_of_subset_left hi, cell_volume e hR]

/-- The lattice points in the dilate by a positive real scale R. -/
def region (R : ℝ) : Finset G := by
  classical
  exact if h : IsBounded Ω ∧ 0 < R then (finite_region e Ω h.1 h.2).toFinset else ∅

theorem mem_region (hΩ : IsBounded Ω) {R : ℝ} (hR : 0 < R) (n : G) :
    n ∈ region e Ω R ↔ (fun j => (e n j : ℝ) / R) ∈ Ω := by
  classical
  unfold region
  rw [dite_eq_left (And.intro hΩ hR), Set.Finite.mem_toFinset]
  rfl

private lemma pack_count {R : ℝ} (hR : 0 < R) (S : Finset G) {U : Set (Fin D → ℝ)}
    (hU : IsBounded U) (hsub : ∀ n ∈ S, cell e R n ⊆ U) :
    (S.card : ℝ) ≤ volume.real U * R ^ D := by
  have hs : (⋃ n ∈ S, cell e R n) ⊆ U := Set.iUnion₂_subset hsub
  have hd : Set.PairwiseDisjoint (↑S) (cell e R) :=
    fun _ _ _ _ h => cell_disjoint e hR h
  have h := measureReal_mono (μ := volume) hs hU.measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun n _ => by rw [cell_volume e hR]; exact ENNReal.ofReal_ne_top)] at h
  simp only [measureReal_def, cell_volume e hR,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / R) ^ D), Finset.sum_const,
    nsmul_eq_mul] at h
  rw [one_div, inv_pow, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (by positivity : 0 < R ^ D)).mp h

theorem region_card_bound (hΩ : IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ((region e Ω R).card : ℝ) ≤ C * R ^ D := by
  let U := thickening 1 Ω
  have hu : 0 ≤ volume.real U := measureReal_nonneg
  refine ⟨volume.real U + 1, by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  refine (pack_count e hp _ (show IsBounded U from hΩ.thickening) ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro n hn z hz
  refine mem_thickening_iff.mpr ⟨pt e R n, (mem_region e Ω hΩ hp n).mp hn, ?_⟩
  have h₁ : 1 / R < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  exact (show dist z (pt e R n) < (1 / R) / 2 from mem_ball.mp hz).trans (by linarith)

private lemma shift_dist {R : ℝ} (hR : 0 < R) (n i : G) :
    dist (pt e R n) (pt e R (n - i)) = ‖fun j => (e i j : ℝ)‖ / R := by
  have hd : pt e R n - pt e R (n-i) = R⁻¹ • (fun j => (e i j : ℝ)) := by
    funext j
    simp only [Pi.sub_apply, pt, map_sub, Int.cast_sub, Pi.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_eq_mul_inv, mul_comm]

private lemma translate_bound [DecidableEq G] (S : Finset G) (i : G)
    (a : G → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    |(∑ n ∈ S, a (n+i)) - ∑ n ∈ S, a n| ≤ 2 * ((S \ S.image (fun n => n+i)).card : ℝ) := by
  let T := S.image (fun n => n+i)
  have hinj : Function.Injective (fun n : G => n+i) := fun _ _ h => add_right_cancel h
  have he : ∑ n ∈ T, a n = ∑ n ∈ S, a (n+i) := Finset.sum_image hinj.injOn
  have hc : T.card = S.card := Finset.card_image_of_injective S hinj
  have hc' : (T \ S).card = (S \ T).card := by
    have h₁ := Finset.card_sdiff_add_card_inter T S
    have h₂ := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm T S] at h₁
    omega
  have hb (F : Finset G) : |∑ n ∈ F, a n| ≤ (F.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := F) (fun n _ => ha n)
  rw [← he, ← Finset.sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ((add_le_add (hb (T \ S)) (hb (S \ T))).trans ?_)
  rw [hc', two_mul]

/-- Uniform in all one-bounded functions, with the same real scale as
the correlation hypotheses. No positive-volume assumption is needed. -/
theorem region_shift (hΩ : IsBounded Ω) (hboundary : volume (frontier Ω) = 0)
    (i : G) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ a : G → ℝ, (∀ n, |a n| ≤ 1) →
      |(∑ n ∈ region e Ω R, a (n+i)) - ∑ n ∈ region e Ω R, a n| ≤ δ * R ^ D := by
  classical
  have hb : IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  have ht := tendsto_measure_thickening_of_isClosed (μ := volume) (s := frontier Ω)
    ⟨1, zero_lt_one, hb.thickening.measure_lt_top.ne⟩ isClosed_frontier
  rw [hboundary] at ht
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      volume (thickening r (frontier Ω)) < ENNReal.ofReal (δ / 2) :=
    eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (half_pos hδ))))
  obtain ⟨r, hr, hsmall⟩ := hs.exists
  let U := thickening r (frontier Ω)
  have hsmall' : volume.real U ≤ δ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le hsmall.le
  let L := ‖fun j => (e i j : ℝ)‖
  filter_upwards [eventually_gt_atTop ((1 + L) / r), eventually_gt_atTop (0:ℝ)]
    with R hbig hR
  let S := region e Ω R
  let T := S.image (fun n => n+i)
  have hsub : ∀ n ∈ S \ T, cell e R n ⊆ U := by
    intro n hn z hz
    obtain ⟨hnS, hnT⟩ := Finset.mem_sdiff.mp hn
    have hx : pt e R n ∈ Ω := (mem_region e Ω hΩ hR n).mp hnS
    have hy : pt e R (n - i) ∈ Ωᶜ := by
      intro hy
      exact hnT (Finset.mem_image.mpr
        ⟨n - i, (mem_region e Ω hΩ hR _).mpr hy, sub_add_cancel _ _⟩)
    obtain ⟨w, hw, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (Set.nonempty_compl.mp ⟨_, hy⟩)
    refine mem_thickening_iff.mpr ⟨w, hw, (dist_triangle _ (pt e R n) _).trans_lt ?_⟩
    have h₁ : dist z (pt e R n) < (1/R)/2 := mem_ball.mp hz
    have h₂ : dist (pt e R n) w ≤ L / R := by
      rw [← hd]
      exact (infDist_le_dist_of_mem hy).trans_eq (shift_dist e hR n i)
    have h₃ : 1/R + L/R < r := by
      rw [← add_div, div_lt_iff₀ hR, mul_comm]
      exact (div_lt_iff₀ hr).mp hbig
    linarith [show 0 < 1/R by positivity]
  intro a ha
  have hc := pack_count e hR (S \ T) (show IsBounded U from hb.thickening) hsub
  refine (translate_bound S i a ha).trans ?_
  calc
    _ ≤ 2 * (δ / 2 * R ^ D) :=
      mul_le_mul_of_nonneg_left (hc.trans
        (mul_le_mul_of_nonneg_right hsmall' (by positivity))) (by norm_num)
    _ = _ := by ring

end SarnakK
