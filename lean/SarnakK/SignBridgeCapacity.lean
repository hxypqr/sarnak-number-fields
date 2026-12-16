module

public import SarnakK.SignBridgeProgram
public import SarnakK.TimedBoxMass

/-!
# Uniform energy of the first harmonic test

The boxes of any alignment cover the inner half of the sampling
cube. The number of addresses therefore absorbs the largest local
norm of a retained site, uniformly in the alignment and radius.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem mass_cap {L R : ℝ} {x : 𝓞 K} (hx : x ∈ annulus K L R) :
    OrdinaryLaw.mass x ≤ (L * R)^dK := by
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℝ) = (|Algebra.norm ℚ (x : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton,← Algebra.coe_norm_int,← Int.cast_abs,
      Rat.cast_intCast,← Int.natCast_natAbs,Int.cast_natCast]
  rw [OrdinaryLaw.mass,hn,← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ v : InfinitePlace K, (L * R)^v.mult := by
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg v _) _) ?_
      intro v _
      apply pow_le_pow_left₀ (apply_nonneg v _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact ((mem_annulus.mp hx) _).2
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

theorem aligned_coverage (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {r : ℝ} (hs : (H:ℝ) ≤ r/2) (z : ModRing K H) :
    centredBox e (r/2) ⊆ Finset.univ.image (address e hH (centredBox e r) z) := by
  have hp : 0 ≤ r := by linarith only [hs,Nat.cast_nonneg (α:=ℝ) H]
  have hm : ⌊r/2⌋₊ + H ≤ ⌊r⌋₊ := by
    apply (Nat.le_floor_iff hp).mpr
    rw [Nat.cast_add]
    linarith only [hs,Nat.floor_le (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2))]
  intro n hn
  obtain ⟨x,hx⟩ := (cube_reduction_bijective e hH).2 (reduceMod K H n - z)
  have hn' : n - x.val ∈ alignedClass H (centredBox e r) z := by
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_centredBox e _ _).mpr
      intro j
      rw [map_sub,Pi.sub_apply]
      have h₁ := (mem_centredBox e _ _).mp hn j
      have h₂ := (mem_cube_coords e _ _).mp x.property j
      omega
    · change reduceMod K H x.val = reduceMod K H n - z at hx
      rw [map_sub,hx,sub_sub_cancel]
  exact Finset.mem_image.mpr ⟨(⟨_,hn'⟩,x),Finset.mem_univ _,sub_add_cancel _ _⟩

theorem aligned_lower (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {r : ℝ} (hs : (H:ℝ) ≤ r/2) (z : ModRing K H) :
    (r/2)^dK ≤ (Fintype.card (↥(alignedClass H (centredBox e r) z) × ↥(cube e H)) : ℝ) := by
  have hc := (Finset.card_le_card (aligned_coverage e hH hs z)).trans Finset.card_image_le
  rw [centredBox_card,Finset.card_univ] at hc
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_pow] at hc'
  refine (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hs) ?_ _).trans hc'
  push_cast
  linarith only [Nat.lt_floor_add_one (r/2),Nat.cast_nonneg (α:=ℝ) ⌊r/2⌋₊]

theorem initial_size (e : Coordinates K) {B L M : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hM : (L / (B/2))^dK ≤ M) {P H : ℕ} (hP : 0 < P) (hH : 0 < H) :
    ∀ᶠ X : ℝ in atTop, InitialSize e H (region e (Metric.closedBall 0 (B*P)) X)
      (annulus K L (P*X)) M := by
  have ht : Tendsto (fun X : ℝ => B * P * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*H:ℝ)),eventually_gt_atTop 0]
    with X hs hx z n hn
  rw [region_closedBox e (by positivity) hx]
  have hp : (H:ℝ) ≤ B * P * X / 2 := by linarith only [hs]
  refine (mass_cap hn).trans ?_
  calc
    _ = (L / (B/2))^dK * (B * P * X / 2)^dK := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul hM (aligned_lower e hH hp z) (by positivity)
      (le_trans (by positivity) hM)

end SarnakK.WeightedDescent.Harmonic
