module

public import SarnakK.KaiKSmallCount
public import SarnakK.MixedKKaiPrincipal
public import SarnakK.MixedKKaiCutoff

/-!
# The small von Mangoldt term in Vaughan's decomposition

A packing bound at each archimedean place makes the small-norm
contribution negligible on the full coordinate box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Slab

theorem room (c : ℕ) : ∀ᶠ N : ℕ in atTop,
    (c:ℝ) * Real.log (N:ℝ)^2 ≤ (root N:ℝ) * Real.exp (-(Real.log (N:ℝ)^(1/20:ℝ))) := by
  filter_upwards [logN_tendsto.eventually (eventually_ge_atTop (c:ℝ)),
    logN_tendsto.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    logN_tendsto.eventually (log_rpow_bound (by norm_num : (0:ℝ)<1) 18),
    logN_tendsto.eventually (rpow_gap (by norm_num : (1/20:ℝ)<1) 6)]
    with N hc hl hN hlog hs
  let L := Real.log (N:ℝ)
  change 0 < L at hl
  change (c:ℝ) ≤ L at hc
  change 18 * Real.log L ≤ L^(1:ℝ) at hlog
  change 6 * L^(1/20:ℝ) ≤ L^(1:ℝ) at hs
  rw [Real.rpow_one] at hlog hs
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hl.le 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil ((N:ℝ)^(1/3:ℝ)))
    (Real.exp_pos _).le)
  change L * L^2 ≤ (N:ℝ)^(1/3:ℝ) * Real.exp (-(L^(1/20:ℝ)))
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
    Real.log_rpow (by positivity),Nat.cast_ofNat]
  change Real.log L + 2 * Real.log L ≤ 1/3 * L + _
  linarith only [hlog,hs]

theorem small_mean {D B R C L E : ℝ} (hR : 0 < R) (hB : 0 < B) (hL : 0 ≤ L)
    (hD : D*R ≤ C*B) (hE : C*L ≤ R*E) : D*L / B ≤ E := by
  rw [div_le_iff₀ hB]
  apply le_of_mul_le_mul_left _ hR
  calc
    _ = D*R * L := by ring
    _ ≤ C*B * L := mul_le_mul_of_nonneg_right hD hL
    _ = C*L * B := by ring
    _ ≤ R*E * B := mul_le_mul_of_nonneg_right hE hB.le
    _ = _ := by ring

end Slab

theorem small_lambda (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, (𝔼 x ∈ centredBox e N,
      |if (Ideal.span {x}).absNorm ≤ ⌈(N:ℝ)^((dK:ℝ)/3)⌉₊ then principalMangoldt x else 0|) ≤
        Real.exp (-(Real.log (N:ℝ)^(1/20:ℝ))) := by
  filter_upwards [Slab.room (Slab.factor e),principal_polylog e,eventually_gt_atTop 0]
    with N hr hm hN
  let B := centredBox e N
  let U := ⌈(N:ℝ)^((dK:ℝ)/3)⌉₊
  let D := B.filter (fun x => (Ideal.span {x}).absNorm ≤ U)
  have hb : 0 < (B.card:ℝ) := by
    have hz : (0:𝓞 K) ∈ B := by simp [B,mem_centredBox]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,hz⟩)
  have hD : (D.card:ℝ) * (Slab.root N:ℝ) ≤ (Slab.factor e:ℝ) * B.card := by
    exact_mod_cast Slab.small_count e hN
  rw [Finset.expect_eq_sum_div_card]
  refine le_trans ?_ (Slab.small_mean (Nat.cast_pos.mpr (Slab.root_bound hN).1)
    hb (by positivity) hD hr)
  apply div_le_div_of_nonneg_right _ hb.le
  rw [← nsmul_eq_mul,← Finset.sum_const]
  change (∑ x ∈ B, |if (Ideal.span {x}).absNorm ≤ U then principalMangoldt x else 0|) ≤
    ∑ _ ∈ D, Real.log (N:ℝ)^2
  unfold D
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · exact hm x hx
  simp

end SarnakK.PrimeClasses.Kai
