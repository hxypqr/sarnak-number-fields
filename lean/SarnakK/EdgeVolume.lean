module

public import SarnakK.EdgePacking
public import SarnakK.CharBridgeClose

/-!
# Upper Haar volume in the period quotient in the field dimension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem chart_close (hR : 4^2 < Real.exp R.step)
    {x y : Vˣ} (hx : ‖x.val-1‖ ≤ 1/2) (hy : ‖y.val-1‖ ≤ 1/2)
    {r : ℝ} (hr : r ≤ 1/2) {a b : R.Torus} (ha : a ∈ R.ball r) (hb : b ∈ R.ball r)
    (he : R.project x * a = R.project y * b) :
    dist x.val y.val ≤ 4*r := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  change ‖u.val-1‖ < r at hu
  change ‖v.val-1‖ < r at hv
  have hm : x*u = y*v := R.project_injective (by norm_num) hR
    (band_product le_rfl hx (hu.le.trans hr)).1 (band_product le_rfl hy (hv.le.trans hr)).1
    (by rwa [map_mul,map_mul])
  have ht : x.val*u.val = y.val*v.val := congrArg Units.val hm
  rw [dist_eq_norm,show x.val-y.val = y.val*(v.val-1)-x.val*(u.val-1) by
    rw [mul_sub,mul_sub,ht];ring]
  refine (norm_sub_le _ _).trans ?_
  have he₁ := (norm_mul_le y.val (v.val-1)).trans (mul_le_mul
    (mixedBand_size (band_near_one hy)) hv.le (norm_nonneg _) (by norm_num))
  have he₂ := (norm_mul_le x.val (u.val-1)).trans (mul_le_mul
    (mixedBand_size (band_near_one hx)) hu.le (norm_nonneg _) (by norm_num))
  linarith

set_option maxHeartbeats 900000 in
theorem ball_upper (hR : 4^2 < Real.exp R.step) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    μ.real (R.ball r) ≤ (8*r)^dK := by
  rw [← mixedEmbedding.finrank,show 8*r = 4*r/(1/2) by ring]
  refine small_chart_packing (u:=(1:V)) (by norm_num) (by positivity) ?_
  intro s hs hd
  let u (x : V) : Vˣ := if h : ‖1-x‖ < 1 then Units.oneSub (1-x) h else 1
  have hu (x : V) (hx : x ∈ s) : (u x).val = x ∧ ‖(u x).val-1‖ ≤ 1/2 := by
    have hn := Metric.mem_closedBall.mp (hs hx)
    rw [dist_eq_norm] at hn
    have hl : ‖1-x‖ < 1 := by rw [norm_sub_rev]; linarith
    simp only [u,dite_eq_left hl,Units.val_oneSub,sub_sub_cancel,true_and,hn]
  let F (x : V) := (fun t => (R.project (u x))⁻¹ * t) ⁻¹' R.ball r
  have hdis : Set.PairwiseDisjoint (↑s) F := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h := R.chart_close hR (hu x hx).2 (hu y hy).2 hr' ht ht'
      (by simp only [mul_inv_cancel_left])
    rw [(hu x hx).1,(hu y hy).1] at h
    exact (hd x hx y hy hxy).not_ge h
  have hmeas (x : V) : MeasurableSet (F x) :=
    ((R.ball_open r).preimage (show Continuous (fun t => (R.project (u x))⁻¹ * t) by fun_prop)).measurableSet
  have hv (x : V) : μ.real (F x) = μ.real (R.ball r) := by
    unfold F Measure.real
    rw [measure_preimage_mul]
  have h : μ.real (⋃ x ∈ s, F x) ≤ 1 := measureReal_le_one
  rw [measureReal_biUnion_finset hdis (fun i _ => hmeas i) (fun _ _ => measure_ne_top μ _)] at h
  simpa only [hv,Finset.sum_const,nsmul_eq_mul] using h

end SarnakK.PrimeTransfer.ArchPeriod
