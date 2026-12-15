module

public import SarnakK.Reduction

/-!
# A fixed Jordan region containing the archimedean annuli

The canonical embedding sends an integral basis to a complex basis.
Prescribing the chosen integral coordinates on this basis gives a bounded
linear map back to coordinate space.
-/

@[expose] public section
namespace SarnakK
open Filter Metric MeasureTheory NumberField
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem coordinates_from_embeddings (e : Coordinates K) :
    ∃ T : ((K →+* ℂ) → ℂ) →L[ℂ] (Fin (Module.finrank ℚ K) → ℂ),
      ∀ x : 𝓞 K, T (canonicalEmbedding K (x : K)) = fun j => (e x j : ℂ) := by
  let u : 𝓞 K →+ (Fin (Module.finrank ℚ K) → ℂ) :=
    { toFun := fun x j => (e x j : ℂ)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let w := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let b := RingOfIntegers.basis K
  let A := (canonicalEmbedding.latticeBasis K).constr ℂ (fun i => u (b i))
  have hw (i) : w (b i) = canonicalEmbedding.latticeBasis K i := by
    change canonicalEmbedding K (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) = _
    rw [canonicalEmbedding.latticeBasis_apply, integralBasis_apply]
  refine ⟨A.toContinuousLinearMap, fun x => ?_⟩
  change A (w x) = u x
  rw [← b.sum_repr x]
  simp only [map_sum, map_zsmul, hw, A, Module.Basis.constr_basis]

private lemma null_box_frontier {D : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (frontier (closedBall (0 : Fin D → ℝ) r)) = 0 := by
  let z := (0 : Fin D → ℝ)
  have hs : frontier (closedBall z r) ⊆ closedBall z r \ ball z r := by
    rw [frontier, isClosed_closedBall.closure_eq]
    exact fun _ hx => ⟨hx.1, fun hb => hx.2 (interior_maximal ball_subset_closedBall isOpen_ball hb)⟩
  have hfin : volume (ball z r) ≠ ⊤ := by
    rw [Real.volume_pi_ball _ hr]
    exact ENNReal.ofReal_ne_top
  refine measure_mono_null hs ?_
  rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hfin,
    Real.volume_pi_closedBall _ hr.le, Real.volume_pi_ball _ hr, tsub_self]

theorem annulus_cover (e : Coordinates K) (L : ℝ) (hL : 1 < L) :
    ∃ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω ∧
      volume (frontier Ω) = 0 ∧
      ∀ᶠ X : ℝ in atTop, annulus K L X ⊆ region e Ω X := by
  have hl := zero_lt_one.trans hL
  obtain ⟨T, hT⟩ := coordinates_from_embeddings e
  let r := ‖T‖ * L + 1
  have hr : 0 < r := by unfold r; positivity
  let Ω := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) r
  have hΩ : Bornology.IsBounded Ω := isBounded_closedBall
  refine ⟨Ω, hΩ, null_box_frontier hr, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  intro n hn
  have he : ‖canonicalEmbedding K (n : K)‖ ≤ L * X :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun φ => ((mem_annulus.mp hn) φ).2)
  have hc := (T.le_opNorm (canonicalEmbedding K (n : K))).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [hT] at hc
  apply (mem_region e Ω hΩ hX _).mpr
  unfold Ω
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => ?_
  have hj := (norm_le_pi_norm (fun i => (e n i : ℂ)) j).trans hc
  simp only [Complex.norm_intCast, ← mul_assoc] at hj
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hX, div_le_iff₀ hX]
  exact hj.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hX.le)

end SarnakK
