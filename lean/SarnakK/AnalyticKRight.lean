module

public import SarnakK.AnalyticKProfile

/-! # Bounded Gamma profiles on the positive part of the strip -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex MeasureTheory Set
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem InfinityType.profile_ne_zero (P : InfinityType K) {s : ℂ} (hs : 0 < s.re) :
    P.profile s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have h₀ : 0 ≤ P.offset v := by unfold InfinityType.offset; split <;> positivity
  have hr : 0 < (P.argument v s).re := by
    simp only [InfinityType.argument,add_re,mul_I_re,ofReal_im,neg_zero,ofReal_re]
    linarith
  unfold InfinityType.factor
  split
  · exact Gammaℝ_ne_zero_of_re_pos hr
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hr)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re,one_re]; linarith))

theorem InfinityType.profile_diff (P : InfinityType K) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ P.profile s := by
  have h := (P.inv_entire s).inv (inv_ne_zero (P.profile_ne_zero hs))
  change DifferentiableAt ℂ (fun z => ((P.profile z)⁻¹)⁻¹) s at h
  simpa only [inv_inv] using h

theorem InfinityType.profile_bound (P : InfinityType K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 4 → ‖P.profile z‖ ≤ A := by
  let B (x : ℝ) := ‖mellinTilt (1/2) P.heat x‖ + ‖mellinTilt 4 P.heat x‖
  have hB : Integrable B :=
    (P.heat_moment (s:=1/2) (by norm_num)).integrable.norm.add
      (P.heat_moment (s:=4) (by norm_num)).integrable.norm
  refine ⟨∫ x, B x,integral_nonneg (fun x => add_nonneg (norm_nonneg _)
    (norm_nonneg _)),fun z hz hz' => ?_⟩
  rw [← (P.heat_moment (s:=z) (by linarith)).value]
  apply norm_integral_le_of_norm_le hB
  filter_upwards with x
  have he (s : ℂ) : ‖mellinTilt s P.heat x‖ = Real.exp (s.re*x) * ‖P.heat x‖ := by
    simp [mellinTilt,norm_exp]
  unfold B
  rcases le_total x 0 with hx|hx
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    rw [he,he]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (by simpa using hz) hx)) (norm_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
  rw [he,he]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by simpa) hx)) (norm_nonneg _)

def InfinityType.complete (P : InfinityType K) (q : ℝ) (L : ℂ → ℂ) (s : ℂ) :=
  (q:ℂ)^(s/2) * P.profile s * L s

theorem InfinityType.complete_diff (P : InfinityType K) {q : ℝ} (hq : 0 < q)
    {L : ℂ → ℂ} (hd : Differentiable ℂ L) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (P.complete q L) s := by
  have h : Differentiable ℂ (fun z : ℂ => (q:ℂ)^(z/2)) :=
    (differentiable_id.div_const (2:ℂ)).const_cpow (.inl (ofReal_ne_zero.mpr hq.ne'))
  exact ((h s).mul (P.profile_diff hs)).mul (hd s)

theorem InfinityType.complete_bound (P : InfinityType K) {q : ℝ} (hq : 0 < q)
    {L : ℂ → ℂ} (hg : QuadraticStrip L) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re < 4 →
      ‖P.complete q L s‖ ≤ A * Real.exp (B * (1+|s.im|)^2) := by
  obtain ⟨C,hC,h⟩ := P.profile_bound
  obtain ⟨A,B,hA,hB,k⟩ := (QuadraticOrder.half_power hq).strip.mul hg
  refine ⟨C*A,B,by positivity,hB,fun s hs hs' => ?_⟩
  rw [InfinityType.complete,mul_comm _ (P.profile s),mul_assoc,norm_mul,mul_assoc C A]
  exact mul_le_mul (h s hs hs'.le) (k s ⟨by linarith,hs'⟩) (norm_nonneg _) hC

end SarnakK.Hecke
