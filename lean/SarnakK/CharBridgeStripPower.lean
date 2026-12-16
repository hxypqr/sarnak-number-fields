module

public import SarnakK.CharBridgeConvexity

/-! # One fixed vertical strip with a variable archimedean parameter -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


/-- Quadratic exponential growth, with no uniformity in either constant. -/
def QuadraticStrip (f : ℂ → ℂ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ,
    -3/2 < s.re ∧ s.re < 4 → ‖f s‖ ≤ A * Real.exp (B * (1 + |s.im|) ^ 2)

private theorem QuadraticStrip.bounded {f : ℂ → ℂ} (h : QuadraticStrip f)
    (hd : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo (-3/2) 4))
    {C : ℝ} (hc : ∀ z : ℂ, z.re = -3/2 ∨ z.re = 4 → ‖f z‖ ≤ C)
    {z : ℂ} (hz : z.re ∈ Icc (-3/2) 4) : ‖f z‖ ≤ C := by
  obtain ⟨A,B,hA,hB,hf⟩ := h
  refine PhragmenLindelof.vertical_strip hd ?_ (fun s hs => hc s (.inl hs))
    (fun s hs => hc s (.inr hs)) hz.1 hz.2
  refine ⟨1/2, (lt_div_iff₀ (by norm_num)).mpr (by linarith [Real.pi_gt_three]),
    16*B, Asymptotics.IsBigO.of_bound A (Filter.eventually_inf_principal.mpr ?_)⟩
  refine Filter.Eventually.of_forall fun s hs => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (hf s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  rw [mul_comm 16, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h₀ := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1/2 * |s.im|)
  nlinarith [abs_nonneg s.im]

/-- Dividing by a shifted monomial retains a single power of the conductor
throughout the strip. The shift depends on the infinity type. -/
theorem QuadraticStrip.polynomial {f : ℂ → ℂ} (h : QuadraticStrip f)
    (hd : Differentiable ℂ f) {M : ℝ} (hM : 1 ≤ M) {A : ℝ} (hA : 0 ≤ A) (k : ℕ)
    (hc : ∀ z : ℂ, z.re = -3/2 ∨ z.re = 4 → ‖f z‖ ≤ A * (3+M+|z.im|)^k)
    {z : ℂ} (hz : z.re ∈ Icc (-3/2) 4) :
    ‖f z‖ ≤ A * 6^k * (3+M+|z.im|)^k := by
  let w (s : ℂ) := s + ((5+M:ℝ):ℂ)
  let g (s : ℂ) := f s / (w s)^k
  have hr (s : ℂ) (hs : -3/2 ≤ s.re) : 3+M ≤ ‖w s‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [w,Complex.add_re,Complex.ofReal_re]
    linarith
  have hp (s : ℂ) (hs : -3/2 ≤ s.re) : 1 ≤ ‖w s‖ ^ k :=
    one_le_pow₀ ((show 1 ≤ 3+M by linarith).trans (hr s hs))
  have he (s : ℂ) : ‖g s‖ = ‖f s‖ / ‖w s‖ ^ k := by unfold g; rw [norm_div,norm_pow]
  have hq : QuadraticStrip g := by
    obtain ⟨A',B,hA',hB,hf⟩ := h
    refine ⟨A',B,hA',hB,fun s hs => ?_⟩
    rw [he]
    exact (div_le_self (norm_nonneg _) (hp s hs.1.le)).trans (hf _ hs)
  have hg : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-3/2) 4) := by
    apply DifferentiableOn.diffContOnCl
    have hs : closure (Complex.re ⁻¹' Ioo (-3/2) 4) ⊆ Complex.re ⁻¹' Ici (-3/2) :=
      closure_minimal (fun _ h => h.1.le) (isClosed_Ici.preimage Complex.continuous_re)
    refine hd.differentiableOn.div ((differentiableOn_id.add_const _).pow k) ?_
    intro s hs'
    exact norm_pos_iff.mp (by rw [norm_pow]; exact zero_lt_one.trans_le (hp s (hs hs')))
  have hb (s : ℂ) (hs : s.re = -3/2 ∨ s.re = 4) : ‖g s‖ ≤ A*2^k := by
    have ha : -3/2 ≤ s.re := by rcases hs with hs | hs <;> linarith
    have hi : |s.im| ≤ ‖w s‖ := by simpa [w] using Complex.abs_im_le_norm (w s)
    rw [he, div_le_iff₀ (zero_lt_one.trans_le (hp s ha)), mul_assoc, ← mul_pow]
    exact (hc _ hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := abs_nonneg s.im; linarith) (by linarith [hr s ha,hi]) k) hA)
  have hb' := hq.bounded hg hb hz
  rw [he, div_le_iff₀ (zero_lt_one.trans_le (hp z hz.1)), mul_assoc, ← mul_pow] at hb'
  rw [mul_assoc, ← mul_pow]
  refine hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hA)
  have hw := Complex.norm_le_abs_re_add_abs_im (w z)
  simp only [w,Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero,
    abs_of_nonneg (show 0 ≤ z.re+(5+M) by linarith [hz.1])] at hw
  unfold w
  linarith [hz.2,abs_nonneg z.im]

end SarnakK.Hecke