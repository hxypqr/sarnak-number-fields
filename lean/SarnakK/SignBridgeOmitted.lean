module

public import SarnakK.SignBridgePhase
public import SarnakK.SignBridgePadBound
public import SarnakK.AnnulusTail
public import SarnakK.HeckeBridgeCube
public import SarnakK.TimedBoxMass

/-!
# Truncation of the initial harmonic test

At a fixed lower scale every cube centred in an annulus lies in its
doubling when the sampling radius is large. The bad centres cost a
bounded weight each. Their number is small by the archimedean tail
estimate, with the same width at every lower scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem fixed_slide (e : Coordinates K) (H : ℕ) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ R : ℝ in atTop, ∀ n ∈ annulus K L R, ∀ x ∈ cube e H,
      n + x ∈ annulus K (2*L) R := by
  obtain ⟨B,_,hb⟩ := cube_embedding_cap e
  have hl := zero_lt_one.trans hL
  filter_upwards [eventually_ge_atTop (B*H*(2*L)),eventually_gt_atTop 0] with R hs hr n hn x hx
  apply mem_annulus.mpr
  intro φ
  have hn' := mem_annulus.mp hn φ
  have hc := (hb H x hx φ).trans ((le_div_iff₀ (by positivity : 0 < 2*L)).mpr hs)
  rw [show φ ((n + x : 𝓞 K) : K) = φ (n : K) + φ (x : K) by
    simp only [RingOfIntegers.coe_eq_algebraMap,map_add]]
  constructor
  · have hd := norm_sub_le (φ (n : K) + φ (x : K)) (φ (x : K))
    rw [add_sub_cancel_right] at hd
    have he : R / L = 2 * (R / (2 * L)) := by ring
    linarith only [hd,hc,hn'.1,he]
  · refine (norm_add_le _ _).trans ?_
    have hq := div_le_self hr.le (by linarith only [hL] : 1 ≤ 2 * L)
    linarith only [hn'.2,hc,hq,le_mul_of_one_le_left hr.le hL.le]

theorem omitted_sum (e : Coordinates K) {H : ℕ} (T A V S : Finset (𝓞 K))
    (hs : ∀ n ∈ S, ∀ x ∈ cube e H, n+x ∈ V)
    {M : ℝ} (hm : ∀ n : 𝓞 K, (𝔼 i : ↥(cube e H), markAt T (n+i.val)) ≤ M) :
    (∑ n ∈ A, omitted e (H:=H) T V n) ≤ (A \ S).card * M := by
  rw [← Finset.sum_subset (Finset.sdiff_subset (s:=A) (t:=S)) (f:=omitted e (H:=H) T V)
    (fun n hn h => by
      have hn' : n ∈ S := by_contra fun hout => h (Finset.mem_sdiff.mpr ⟨hn,hout⟩)
      simp [omitted,fun x : ↥(cube e H) => hs n hn' x.val x.property])]
  refine (Finset.sum_le_sum (g:=fun _ => M) ?_).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  intro n _
  refine (Finset.expect_le_expect ?_).trans (hm n)
  intro x _
  split
  · exact markAt_nonneg _ _
  · exact le_rfl

theorem omitted_bound (e : Coordinates K) (Q : BallSupply K) {B δ : ℝ} (hb : 0 < B)
    (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ P : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ region e (Metric.closedBall 0 (B*P)) X,
        omitted e (H:=paddedSide P) (Q.T P) (annulus K (2*L) (P*X)) n) ≤
        (δ * ((2*B)^dK * (P:ℝ)^dK)) * X^dK := by
  obtain ⟨M,hM,hm⟩ := markAt_mean_larger e Q
  have hp := zero_lt_one.trans_le hM
  have ha := annulus_tail e (Metric.closedBall 0 B) Metric.isBounded_closedBall
    (δ * (2*B)^dK / M) (by positivity)
  filter_upwards [ha,eventually_gt_atTop 1] with L hL hl
  filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with P hm' hP
  have ht : Tendsto (fun X : ℝ => P * X) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually hL,ht.eventually (fixed_slide e (paddedSide P) hl),
    eventually_gt_atTop 0] with X hs hslide hx
  have hreg : region e (Metric.closedBall 0 (B*P)) X =
      region e (Metric.closedBall 0 B) (P*X) := by
    rw [region_closedBox e (by positivity) hx,region_closedBox e hb.le (by positivity),mul_assoc]
  rw [hreg]
  refine (omitted_sum e _ _ _ _ hslide (hm' _ (paddedSide_ge P))).trans ?_
  refine (mul_le_mul_of_nonneg_right hs hp.le).trans_eq ?_
  rw [mul_pow (P:ℝ) X]
  field_simp

end SarnakK.WeightedDescent.Harmonic
