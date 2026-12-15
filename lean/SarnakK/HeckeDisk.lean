module

public import SarnakK.HeckeRegular

/-!
# A zero-free disk estimate for the logarithmic derivative

A primitive normalized at the disk center controls the logarithm of
the norm ratio. Borel-Carathéodory and the Schwarz estimate then give
a derivative bound up to distance 1/100 from the boundary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex Metric Set

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.log_primitive (D : Regularized χ) {c : ℂ} (hc : c.re = 2) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) (9/8),
      HasDerivAt g (logDeriv D.F (c+u)) u ∧
      (g u).re = Real.log ‖D.F (c+u)‖ - Real.log ‖D.F c‖ := by
  let U := ball (0 : ℂ) (9/8)
  have hu (u : ℂ) (h : u ∈ U) : 7/8 < (c+u).re := by
    rw [add_re, hc]
    linarith [abs_re_le_norm u, neg_le_abs u.re, mem_ball_zero_iff.mp h]
  have ha (u : ℂ) : HasDerivAt (fun v => c + v) 1 u := (hasDerivAt_id' u).const_add c
  have hd : DifferentiableOn ℂ (fun u => logDeriv D.F (c+u)) U := by
    intro u h
    exact ((D.analytic_log _ (hu u h)).differentiableAt.comp u
      (ha u).differentiableAt).differentiableWithinAt
  obtain ⟨g,hg0,hg⟩ := hd.isExactOn_ball.with_val_at 0 0
  let Q := fun u => D.F (c+u) * Complex.exp (-g u)
  have hQ (u : ℂ) (h : u ∈ U) : HasDerivAt Q 0 u := by
    have hf : HasDerivAt (fun v => D.F (c+v)) (deriv D.F (c+u)) u := by
      simpa only [Function.comp_def,mul_one] using
        (D.entire (c+u)).hasDerivAt.comp u (ha u)
    have he : deriv D.F (c+u) * Complex.exp (-g u) +
        D.F (c+u) * (Complex.exp (-g u) * -logDeriv D.F (c+u)) = 0 := by
      rw [logDeriv_apply]
      have hn := D.free _ (hu u h)
      field_simp
      ring
    rw [← he]
    exact hf.mul (hg u h).neg.cexp
  refine ⟨g,hg0,?_⟩
  intro u h
  refine ⟨hg u h,?_⟩
  have hdQ : DifferentiableOn ℂ Q U :=
    fun v hv => (hQ v hv).differentiableAt.differentiableWithinAt
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    hdQ (fun v hv => (hQ v hv).deriv) h (mem_ball_self (by norm_num))
  have hn : ‖D.F (c+u)‖ * Real.exp (-(g u).re) = ‖D.F c‖ := by
    simpa only [Q, add_zero, hg0, neg_zero, Complex.exp_zero, mul_one, norm_mul,
      Complex.norm_exp, Complex.neg_re] using congrArg norm he
  have hl := congrArg Real.log hn
  rw [Real.log_mul (norm_ne_zero_iff.mpr (D.free _ (hu u h))) (Real.exp_pos _).ne',
    Real.log_exp] at hl
  linarith

theorem bc_inner {g : ℂ → ℂ} {M : ℝ} (hM : 0 < M) (hg : g 0 = 0)
    (hd : DifferentiableOn ℂ g (ball 0 (9/8)))
    (hb : ∀ u ∈ ball (0 : ℂ) (9/8), (g u).re ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 9/8 - 1/100) :
    ‖deriv g w‖ ≤ 180000 * M := by
  have hsmall (u : ℂ) (hu : u ∈ ball w (1/200)) : ‖u‖ ≤ 9/8 - 1/200 := by
    have ht := norm_add_le (u - w) w
    rw [sub_add_cancel] at ht
    rw [mem_ball,dist_eq_norm] at hu
    linarith
  have hsub : ball w (1/200) ⊆ ball 0 (9/8) :=
    fun u hu => mem_ball_zero_iff.mpr (by linarith [hsmall u hu])
  have hnorm (u : ℂ) (hu : u ∈ ball w (1/200)) : ‖g u‖ ≤ 450 * M := by
    refine (Complex.borelCaratheodory_zero hM hd (fun u h => hb u h)
      (by norm_num) (hsub hu) hg).trans ?_
    rw [div_le_iff₀ (by linarith [hsmall u hu] : 0 < 9/8 - ‖u‖)]
    nlinarith [mul_le_mul_of_nonneg_left (hsmall u hu) hM.le]
  have hm : MapsTo g (ball w (1/200)) (closedBall (g w) (900*M)) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hnorm u hu)
      (hnorm w (mem_ball_self (by norm_num)))).trans_eq (by ring))
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hsub) hm
    (by norm_num)).trans_eq (by ring)

theorem Regularized.disk_log (D : Regularized χ) {z : ℂ}
    (hz : z.re ∈ Icc (7/8 + 1/100) 2) {M : ℝ} (hM : 0 < M)
    (h : ∀ u : ℂ, ‖u‖ < 9/8 →
      Real.log ‖D.F (⟨2,z.im⟩ + u)‖ - Real.log ‖D.F ⟨2,z.im⟩‖ ≤ M) :
    ‖logDeriv D.F z‖ ≤ 180000 * M := by
  let c : ℂ := ⟨2,z.im⟩
  let w : ℂ := ((z.re-2 : ℝ) : ℂ)
  have hw : ‖w‖ ≤ 9/8 - 1/100 := by
    unfold w
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hz.2)]
    linarith [hz.1]
  obtain ⟨g,hg,hg'⟩ := D.log_primitive (c := c) rfl
  have hd : DifferentiableOn ℂ g (ball 0 (9/8)) :=
    fun u hu => (hg' u hu).1.differentiableAt.differentiableWithinAt
  have he := (hg' w (mem_ball_zero_iff.mpr (by linarith))).1.deriv
  have hcw : c+w = z := by
    apply Complex.ext
    · simp [c,w]
      <;> ring
    · simp [c,w]
  rw [hcw] at he
  rw [← he]
  exact bc_inner hM hg hd (fun u hu => (hg' u hu).2.trans_le (h u (mem_ball_zero_iff.mp hu))) hw

end SarnakK.Hecke
