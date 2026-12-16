module

public import SarnakK.TimedLimit
public import SarnakK.BallEnclosure

/-!
# The mass of the common upper law

At every physical scale the finite region of a sup-norm ball is an
integral centred cube. The normalization by the ordinary scale thus
leaves its exact coordinate volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology Metric MeasureTheory PrimeTransfer
open scoped NumberField Classical BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

theorem region_closedBox (e : Coordinates K) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    region e (closedBall (0 : V) a) r = centredBox e (a*r) := by
  ext x
  rw [mem_region e _ isBounded_closedBall hr,mem_closedBall,dist_zero_right,
    mem_centredBox]
  · rw [pi_norm_le_iff_of_nonneg ha]
    refine forall_congr' fun i => ?_
    rw [pt,Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact (Nat.le_floor_iff (mul_nonneg ha hr.le) |>.trans
      (by simp : ((e x i).natAbs : ℝ) ≤ a*r ↔ |(e x i : ℝ)| ≤ a*r)).symm

theorem centredBox_card (e : Coordinates K) (x : ℝ) :
    (centredBox e x).card = (2 * ⌊x⌋₊ + 1) ^ dK := by
  unfold centredBox PrimeClasses.translateWindow
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),card_cube]
  rfl

theorem centred_side_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => ((2 * ⌊a*r⌋₊ + 1 : ℕ) : ℝ) / r) atTop (𝓝 (2*a)) := by
  have h := tendsto_nat_floor_div_atTop.comp (tendsto_id.const_mul_atTop ha)
  have hh := ((h.const_mul (2*a)).add tendsto_inv_atTop_zero)
  rw [mul_one,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,id_eq]
  push_cast
  field_simp
  <;> ring

theorem TimedSamples.closedBox_mass {e : Coordinates K} {a : ℝ} (ha : 0 < a)
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e (closedBall (0 : V) a) R l μ) (hR : Tendsto R l atTop) :
    μ.real Set.univ = (2*a)^dK := by
  have h1 := h (1 : Y →ᵇ ℝ)
  simp only [BoundedContinuousFunction.one_apply,Finset.sum_const,nsmul_eq_mul,
    mul_one,integral_const,smul_eq_mul] at h1
  refine tendsto_nhds_unique h1 (((centred_side_limit ha).pow dK).comp hR |>.congr' ?_)
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
  simp only [Function.comp_apply,region_closedBox e ha.le hj,centredBox_card,div_pow,Nat.cast_pow]

end SarnakK.OrdinaryLaw
