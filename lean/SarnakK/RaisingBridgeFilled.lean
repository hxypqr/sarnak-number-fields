module

public import SarnakK.RaisingBridgeRegionPull
public import SarnakK.RaisingBridgeShapeMass
public import SarnakK.RaisingBridgeShapeEdges

/-!
# Uniform estimates for all regions of positive relative volume

A single lower bound for the relative volume works simultaneously
for every profile and every intermediate width. All the clipped
return maps then have one common cost.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

structure Filled (J : Finset (𝓞 K)) (L Y b : ℝ) : Prop where
  sub : J ⊆ annulus K (2*L) Y
  card : b * Y^dK ≤ (J.card : ℝ)

theorem filled_shapes (e : Coordinates K) {R W : ℝ} (hR : 1 ≤ R) (hW : 1 < W) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Y : ℝ in atTop, ∀ {r : InfinitePlace K → ℝ} {w : ℝ},
      ProfileBound r R → 2 ≤ w → w ≤ W → Filled (shapeSet r R w Y) (R*W) Y b := by
  have hr := zero_lt_one.trans_le hR
  obtain ⟨b,hb,hvol⟩ := shape_volume e hr
  refine ⟨b,hb,?_⟩
  filter_upwards [hvol,eventually_gt_atTop (0:ℝ)] with Y hv hy
  intro r w h hw hw'
  have hw₀ : 0 < w := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hw' hr.le
  have h₂ := h₁.trans (le_mul_of_one_le_left (by positivity : 0 ≤ R*W)
    (by norm_num : (1:ℝ) ≤ 2))
  exact ⟨Finset.Subset.trans (shapeSet_subset r R w Y)
    (annulus_widen (by positivity) h₂ hy.le),hv h hw⟩

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1000000 in
theorem CutModel.filled_pull (model : CutModel e S) {L b : ℝ} (hL : 1 < L) (hb : 0 < b) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ {I J : Finset (𝓞 K)} {n h k : ℕ}, 0 < h →
      Filled I L Y b → Filled J L Y b →
      ∀ p ∈ annulus K 2 n, 0 < n →
      (∀ x, onMesh e I (n*h) (p*x) → onMesh e J h x) →
      ∀ X ∈ regionCut e S k I (n*h),
        WaveCost (regionCut e S (k+2*dK) J h) c (primePull p X) := by
  obtain ⟨M,hM,hd⟩ := dilation_diameter e
  obtain ⟨C,_,hg⟩ := annulus_grid e hL
  let c := 1 + ((tiles e (M+1)).card : ℝ)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨c,hc,?_⟩
  filter_upwards [hg 1 zero_lt_one] with Y hY
  intro I J n h k hh hi hj p hp hn hcov X hX
  have hl := zero_lt_one.trans hL
  have G := (hY h hh).region hl hj.sub hb hj.card
  have G' := (hY (n*h) (Nat.mul_pos hn hh)).region hl hi.sub hb hi.card
  exact G.pull G' model hM.le (zero_lt_one.trans_le hc) (le_add_of_nonneg_left zero_le_one)
    (hd rfl p hp) hcov hX

end SarnakK.PrimeTransfer
