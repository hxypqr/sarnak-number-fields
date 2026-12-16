module

public import SarnakK.RaisingBridgeThinBall
public import SarnakK.RaisingBridgeSmoothMark

/-!
# Smooth weights with inverse-polynomial transition widths

A single radius is used throughout. The smooth function is one
outside the thin inner rim and vanishes before reaching the ball
boundary. Its two radii are explicit at all sufficiently large indices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Topology
local notation "V" => mixedEmbedding.mixedSpace K

def stripInner (A : BallSupply K) (u : ℕ) : ℝ := max (A.r/2) (A.r-stripWidth u)

theorem stripInner_bounds (A : BallSupply K) (u : ℕ) :
    0 < stripInner A u ∧ stripInner A u < A.r :=
  ⟨(half_pos A.pos).trans_le (le_max_left _ _),
    max_lt (half_lt_self A.pos) (sub_lt_self _ (stripWidth_pos _))⟩

def stripBump (A : BallSupply K) (u : ℕ) : ContDiffBump (1 : V) :=
  ⟨stripInner A u,(stripInner A u+A.r)/2,(stripInner_bounds A u).1,
    by linarith only [(stripInner_bounds A u).2]⟩

theorem stripBump_inside (A : BallSupply K) (u : ℕ) : (stripBump A u).rOut < A.r := by
  change (stripInner A u+A.r)/2 < A.r
  linarith only [(stripInner_bounds A u).2]

theorem stripBump_radii (A : BallSupply K) :
    ∀ᶠ u : ℕ in atTop, (stripBump A u).rIn = A.r-stripWidth u ∧
      (stripBump A u).rOut = A.r-stripWidth u/2 := by
  have ht : Tendsto stripWidth atTop (𝓝 0) := by
    have hh : Tendsto (fun u : ℕ => (u:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hh
    change Tendsto (fun u : ℕ => 1/((u:ℝ)+1)^4) _ _
    simp only [one_div]
    exact hp.inv_tendsto_atTop
  filter_upwards [(tendsto_order.mp ht).2 _ (half_pos A.pos)] with u hu
  have he : stripInner A u = A.r-stripWidth u := max_eq_right (by linarith)
  refine ⟨he,?_⟩
  change (stripInner A u+A.r)/2 = A.r-stripWidth u/2
  linarith only [he]

theorem smooth_rim_le (A : BallSupply K) (u : ℕ) :
    realMass (A.T (2^u)) - smoothMass A (stripBump A u) u ≤ realMass (innerRim A u) := by
  let w := stripBump A u
  let Q := A.T (2^u)
  let a (q : 𝓞 K) := 1/‖normN q‖ - smoothWeight w u q/‖normN q‖
  have hc : ∑ q ∈ Q, a q = ∑ q ∈ innerRim A u, a q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have hd : radialDistance u q ≤ A.r-stripWidth u :=
      le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hq,h⟩))
    have he : smoothWeight w u q = 1 :=
      w.one_of_mem_closedBall (Metric.mem_closedBall.mpr (hd.trans (le_max_right _ _)))
    unfold a
    rw [he,sub_self]
  unfold realMass smoothMass
  rw [← Finset.sum_sub_distrib]
  exact hc.trans_le (Finset.sum_le_sum fun q _ =>
    sub_le_self _ (div_nonneg (smoothWeight_bounds w u q).1 (norm_nonneg _)))

theorem ThinBall.smooth {A : BallSupply K} (ha : ThinBall A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℕ in atTop, 0 < smoothMass A (stripBump A u) u ∧
      realMass (A.T (2^u)) - smoothMass A (stripBump A u) u ≤
        C / ((u:ℝ)+1)^2 * realMass (A.T (2^u)) := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨_,_,hl⟩ := A.dyadic_lower
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hl,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop C)] with u hr hu hc
  have he := (smooth_rim_le A u).trans hr
  have hm := realMass_pos hu.1 (fun p hq => (A.bounds _ p hq).1)
  have ht : C / ((u:ℝ)+1)^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  exact ⟨by linarith only [he,mul_lt_of_lt_one_left hm ht],he⟩

end SarnakK.PrimeTransfer
