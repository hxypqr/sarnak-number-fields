module

public import SarnakK.Packing
public import SarnakK.CubeCount

/-!
# Sliding a subpower box through an archimedean annulus

The estimate holds simultaneously at every embedding, so a shift cannot
move a point through an inner face of the enlarged annulus. Translation
is injective for each fixed offset and no volume estimate is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology NumberField Metric
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]

theorem Subpower.tendsto_ratio {H : ℕ → ℕ} {X : ℕ → ℝ}
    (hp : Subpower H X) (hh : Tendsto H atTop atTop) (hx : Tendsto X atTop atTop) :
    Tendsto (fun i => (H i : ℝ) / X i) atTop (𝓝 0) := by
  have h : Tendsto (fun i => (H i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hp 2, h.eventually (eventually_gt_atTop (1/δ)),
    h.eventually (eventually_gt_atTop 0), hx.eventually (eventually_gt_atTop 0)]
    with i hi hlarge hH hX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hH.le hX.le), div_lt_iff₀ hX]
  have hmul := (div_lt_iff₀ hδ).mp hlarge
  linarith only [mul_lt_mul_of_pos_right hmul hH, mul_le_mul_of_nonneg_left hi hδ.le]

theorem annulus_slide (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hp : Subpower H X) :
    ∀ᶠ i in atTop, ∀ n ∈ annulus K L (X i), ∀ t ∈ cube e (H i),
      n + t ∈ annulus K (2 * L) (X i) := by
  let Ω := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) 1
  have hΩ : Bornology.IsBounded Ω := isBounded_closedBall
  obtain ⟨B, hB, hbound⟩ := region_embeddings e Ω hΩ
  have hl := zero_lt_one.trans hL
  have h : Tendsto (fun i => (H i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  filter_upwards [h.eventually hbound, h.eventually (eventually_gt_atTop 0),
    hx.eventually (eventually_gt_atTop 0), (hp.tendsto_ratio hh hx).eventually
      (gt_mem_nhds (by positivity : 0 < 1 / (2 * L * B)))] with i hb hH hX hsmall
  have hm : B * (H i : ℝ) ≤ X i / (2 * L) := by
    have ht := (div_lt_div_iff₀ hX (by positivity : 0 < 2 * L * B)).mp hsmall
    rw [le_div_iff₀ (by positivity : 0 < 2 * L)]
    linarith only [ht]
  intro n hn t ht
  have ht' : t ∈ region e Ω (H i : ℝ) := by
    apply (mem_region e Ω hΩ hH t).mpr
    unfold Ω
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hH, div_le_iff₀ hH, one_mul]
    have hj := (mem_cube_coords e _ _).mp ht j
    have ha : |e t j| ≤ (H i : ℤ) := by rw [abs_of_nonneg hj.1]; exact hj.2.le
    exact_mod_cast ha
  apply mem_annulus.mpr
  intro φ
  have hn' := (mem_annulus.mp hn) φ
  have hc := (hb t ht' φ).trans hm
  rw [show φ ((n + t : 𝓞 K) : K) = φ (n : K) + φ (t : K) by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add]]
  constructor
  · have hd := norm_sub_le (φ (n : K) + φ (t : K)) (φ (t : K))
    rw [add_sub_cancel_right] at hd
    have he : X i / L = 2 * (X i / (2 * L)) := by ring
    linarith only [hd, hc, hn'.1, he]
  · refine (norm_add_le _ _).trans ?_
    have hq := div_le_self hX.le (by linarith only [hL] : 1 ≤ 2 * L)
    linarith only [hn'.2, hc, hq, le_mul_of_one_le_left hX.le hL.le]

/-- The threshold is independent of the nonnegative function being slid. -/
theorem annulus_slide_sum (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hp : Subpower H X) :
    ∀ᶠ i in atTop, ∀ f : 𝓞 K → ℝ, (∀ n, 0 ≤ f n) →
      (∑ n ∈ annulus K L (X i), 𝔼 t ∈ cube e (H i), f (n+t)) ≤
        ∑ n ∈ annulus K (2 * L) (X i), f n := by
  filter_upwards [annulus_slide e hL hh hx hp, hh.eventually (eventually_gt_atTop 0)]
    with i hs hi
  intro f hf
  have hne : (cube e (H i)).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_cube]
    exact pow_pos hi _
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le hne fun t ht => ?_
  have hinj : Function.Injective (fun n : 𝓞 K => n + t) := fun _ _ h => add_right_cancel h
  have hsub : (annulus K L (X i)).image (fun n => n + t) ⊆ annulus K (2 * L) (X i) := by
    intro x h
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    exact hs n hn t ht
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n))
  exact (Finset.sum_image (f := f) hinj.injOn).symm.le

end SarnakK
