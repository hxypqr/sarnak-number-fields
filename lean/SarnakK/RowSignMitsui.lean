module

public import SarnakK.HeckeBridgeSupplyRate

/-!
# Uniform Mitsui estimates for the moving prime windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- The normalized open-ball specialization of W. Kai,
*Notes on Mitsui's Prime Number Theorem with Siegel zeros*,
arXiv:2209.11816v3, Theorem 1.2.1, (1.3). Take the unit ideal, A = 2,
X = 2n and the convex open set n • B(1,r). Its volume is (nr)^d
times a fixed positive constant. The error in (1.3) is uniform in
the convex set, so the threshold here precedes the radius. -/
def MitsuiEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ c C a : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    ∀ r : ℝ, 0 < r → r < 1 → ∀ T : ℕ → Finset (𝓞 K), FullBall T r →
      |(∑ y ∈ T n, Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ)) /
        (n : ℝ) ^ Module.finrank ℚ K - c * r ^ Module.finrank ℚ K| ≤
        C * Real.exp (-(a * Real.sqrt (Real.log n)))

theorem MitsuiEstimate.balls (h : MitsuiEstimate K) : MitsuiBalls K := by
  obtain ⟨c,C,a,hc,hC,ha,hs⟩ := h
  intro r hr hr' T hT
  refine ⟨c * r ^ dK,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => a * Real.sqrt (Real.log n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop ha
  have hu : Tendsto (fun n : ℕ => C * Real.exp (-(a * Real.sqrt (Real.log n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs,(tendsto_order.mp hu).2 ε hε] with n hn hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hn r hr hr' T hT) hlt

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

/-- A polynomial bound for the dyadic index makes the uniform error
smaller than half the main term. No rate for a fixed-radius limit is used. -/
private theorem uniform_error {C a W : ℝ} (ha : 0 < a) (hW : 0 < W)
    (i : ℕ) (hi : (C * W / a)^2 * (Real.log 2)⁻¹ ≤ (i : ℝ)) :
    C * Real.exp (-(a * Real.sqrt (Real.log ((2^i:ℕ):ℝ)))) ≤ W⁻¹ := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← div_eq_mul_inv, div_le_iff₀ hlog] at hi
  push_cast
  rw [Real.log_pow,Real.exp_neg,← div_eq_mul_inv,← one_div W,
    div_le_div_iff₀ (Real.exp_pos _) hW,one_mul]
  have hh := (div_le_iff₀ ha).mp (Real.le_sqrt_of_sq_le hi)
  rw [mul_comm _ a] at hh
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem MitsuiEstimate.quantitative (h : MitsuiEstimate K) : QuantitativeBalls K := by
  obtain ⟨c,C,a,hc,hC,ha,hs⟩ := h
  intro H hr
  let W (m : ℕ) := 2/c * ((H m).r⁻¹)^dK
  have hw (m : ℕ) : 0 < W m := by
    have := (H m).pos
    unfold W
    positivity
  have hW : RealTowerBound W := (RealTowerBound.const _).mul
    (hr.pow (fun m => (inv_pos.mpr (H m).pos).le) dK)
    (fun m => pow_nonneg (inv_pos.mpr (H m).pos).le dK)
  have hQ : RealTowerBound (fun m => (C * W m / a)^2 * (Real.log 2)⁻¹) := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    simp only [div_eq_mul_inv]
    refine RealTowerBound.mul (RealTowerBound.pow ?_ ?_ _) (RealTowerBound.const _)
      (fun _ => by positivity)
    · exact ((RealTowerBound.const _).mul hW (fun m => (hw m).le)).mul
        (RealTowerBound.const _) (fun _ => by positivity)
    · intro m
      have := hw m
      positivity
  have ht : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨fun m => W m * ((dK:ℝ)+1),fun m => mul_pos (hw m) (by positivity),
    hW.mul (RealTowerBound.const _) (fun _ => by positivity),?_⟩
  apply ((TowerEventually.index hQ).and (TowerEventually.of_fixed (ht.eventually hs))).mono
  intro m i hi
  have hh := hi.2 (H m).r (H m).pos (H m).small (H m).T (H m).full
  have he := (abs_le.mp (hh.trans (uniform_error ha (hw m) i hi.1))).1
  have heq : (W m)⁻¹ = c*(H m).r^dK/2 := by
    simp only [W,mul_inv_rev,inv_div,← inv_pow,inv_inv]
    ring
  have hmain : (W m)⁻¹ ≤
      (∑ y ∈ (H m).T (2^i), Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ)) /
      ((2^i:ℕ):ℝ)^dK := by linarith only [he,heq]
  rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ (hw m)] at hmain
  exact hmain.trans ((mul_le_mul_of_nonneg_left (weighted_dyadic_upper (H m) i)
    (hw m).le).trans_eq (by ring))

end SarnakK.Hecke
