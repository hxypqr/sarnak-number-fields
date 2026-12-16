module

public import SarnakK.RowSignBallLog
public import SarnakK.HeckeBridgeNarrow
public import SarnakK.HeckeBridgeSupplyRate
public import SarnakK.RaisingBridgeThinBall

/-!
# Both qualitative and quantitative prime supplies from the same linear-forms input
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Hecke
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "V" => mixedEmbedding.mixedSpace K

theorem UniformBallLog.balls (h : UniformBallLog K) : MitsuiBalls K := by
  obtain ⟨c,hc,h⟩ := h
  intro r hr hr' T hT
  obtain ⟨C,_,hC⟩ := h r hr'
  refine ⟨c*r^dK,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hC,(tendsto_order.mp ht).2 ε hε] with n hn he
  rw [Real.dist_eq]
  exact (hn r hr le_rfl T hT).trans_lt he

theorem KaiLinear.balls (h : KaiLinear e) : MitsuiBalls K := h.ball_log.balls

private theorem weighted_dyadic_upper (A : BallSupply K) (i : ℕ) :
    (∑ y ∈ A.T (2^i), Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ)) ≤
      ((dK:ℝ)+1)*((i:ℝ)+1)*((A.T (2^i)).card : ℝ) := by
  rw [mul_comm _ ((A.T (2^i)).card : ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y hy
  have hv := A.bounds (2^i) y hy
  refine (Real.log_le_log (lt_of_lt_of_le (by positivity) hv.2.1) hv.2.2).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  rw [Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : Real.log (5/4) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (dK:ℝ)*i)
  linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) dK]


/-- We only need a uniform estimate for radii at most one half.
The corresponding inner ball supplies a lower bound for each count. -/
theorem UniformBallLog.quantitative_balls (h : UniformBallLog K) : QuantitativeBalls K := by
  have hB := h.balls
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨C,hC,hs⟩ := h (1/2) (by norm_num)
  intro H hr
  let W (m : ℕ) := (2/c * (2:ℝ)^dK) * ((H m).r⁻¹)^dK
  have hw (m : ℕ) : 0 < W m := by
    have := (H m).pos
    unfold W
    positivity
  have hW : RealTowerBound W := (RealTowerBound.const _).mul
    (hr.pow (fun m => (inv_pos.mpr (H m).pos).le) dK)
    (fun m => pow_nonneg (inv_pos.mpr (H m).pos).le dK)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hQ : RealTowerBound (fun m => C * W m * (Real.log 2)⁻¹) :=
    ((RealTowerBound.const C).mul hW (fun m => (hw m).le)).mul
      (RealTowerBound.const _) (fun _ => by positivity)
  have ht : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨fun m => W m * ((dK:ℝ)+1),fun m => mul_pos (hw m) (by positivity),
    hW.mul (RealTowerBound.const _) (fun _ => by positivity),?_⟩
  apply ((TowerEventually.index hQ).and (TowerEventually.of_fixed (ht.eventually hs))).mono
  intro m i hi
  have hm := hw m
  have hr' := (H m).pos
  have hhalf : 0 < (H m).r / 2 := by positivity
  obtain ⟨A,hA,hsub⟩ := (H m).shrink hB hhalf (by linarith)
  have ha : A.r ≤ 1 / 2 := by rw [hA]; linarith [(H m).small]
  have hscale : C * W m ≤ Real.log ((2^i:ℕ):ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp (by rw [div_eq_mul_inv]; exact hi.1)
  have hle : C / Real.log ((2^i:ℕ):ℝ) ≤ (W m)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ ((mul_pos hC hm).trans_le hscale) hm,one_mul]
    exact hscale
  have hh := hi.2 A.r A.pos ha A.T A.full
  have he := (abs_le.mp (hh.trans hle)).1
  have heq : (W m)⁻¹ = c*A.r^dK/2 := by
    unfold W
    rw [mul_inv_rev,mul_inv_rev,inv_div,← inv_pow,inv_inv,hA,div_pow,div_eq_mul_inv ((H m).r^dK)]
    ring
  have hmain : (W m)⁻¹ ≤
      (∑ y ∈ A.T (2^i), Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ)) /
      ((2^i:ℕ):ℝ)^dK := by linarith only [he,heq]
  rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hm] at hmain
  refine (hmain.trans (mul_le_mul_of_nonneg_left (weighted_dyadic_upper A i) hm.le)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (hsub _))) (by positivity)

theorem KaiLinear.quantitative_balls (h : KaiLinear e) : QuantitativeBalls K :=
  h.ball_log.quantitative_balls

/-- A prime window with a thin dyadic rim can be chosen in any
prescribed neighbourhood of the identity. -/
theorem KaiLinear.thin_supply (h : KaiLinear e) {U : Set V} (hU : U ∈ 𝓝 (1 : V)) :
    ∃ A : BallSupply K, Metric.ball (1 : V) A.r ⊆ U ∧ ThinBall A := by
  obtain ⟨A,hA⟩ := h.balls.supply hU
  obtain ⟨B,hB,hthin⟩ := PrimeTransfer.thin_ball A h.balls
  exact ⟨B,(Metric.ball_subset_ball hB.le).trans hA,hthin⟩

theorem KaiLinear.thin_ball (h : KaiLinear e) : ∃ A : BallSupply K, ThinBall A := by
  obtain ⟨A,_,ha⟩ := h.thin_supply Filter.univ_mem
  exact ⟨A,ha⟩

end SarnakK.PrimeClasses
