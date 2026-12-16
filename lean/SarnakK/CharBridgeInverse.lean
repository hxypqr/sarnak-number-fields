module

public import SarnakK.CharBridgeSeries
public import SarnakK.HeckeCenter

/-!
# Reciprocal bound from a zero-free disk

The pole factor is compared with its value at the center. Thus the
bound has no dependence on the imaginary part of an exceptional pole.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Metric Set

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

private theorem Regularized.pole_near_center (D : Regularized χ) {c w : ℂ}
    (hc : c.re = 2) (hw : ‖w‖ ≤ 17/16) :
    ‖poleFactor D.pole (c+w)‖ ≤ 3 * ‖poleFactor D.pole c‖ := by
  cases h : D.pole with
  | none => norm_num [poleFactor]
  | some p =>
    have hp := D.pole_re p h
    have hl : 1 ≤ ‖c-p‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm (c-p)))
      rw [sub_re,hc,hp]
      norm_num
    change ‖c+w-p‖ ≤ 3 * ‖c-p‖
    rw [add_sub_right_comm]
    linarith [norm_add_le (c-p) w]

theorem Regularized.disk_inverse (D : Regularized χ) {z : ℂ} (hz : z.re ∈ Icc (15/16) 2)
    {U M : ℝ} (hM : 0 < M) (hl : -U ≤ Real.log ‖D.f ⟨2,z.im⟩‖)
    (h : ∀ u : ℂ, ‖u‖ < 9/8 →
      Real.log ‖D.F (⟨2,z.im⟩ + u)‖ - Real.log ‖D.F ⟨2,z.im⟩‖ ≤ M) :
    ‖D.invL z‖ ≤ 3 * Real.exp (U + 34 * M) := by
  let c : ℂ := ⟨2,z.im⟩
  let w : ℂ := ((z.re-2 : ℝ) : ℂ)
  have hc : c.re = 2 := rfl
  have hw : ‖w‖ ≤ 17/16 := by
    unfold w
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hz.2)]
    linarith [hz.1]
  have hw' : w ∈ ball (0 : ℂ) (9/8) := mem_ball_zero_iff.mpr (by linarith)
  have hcw : c+w = z := by apply Complex.ext <;> simp [c,w]
  obtain ⟨g,hg,hg'⟩ := D.log_primitive hc
  have hd : DifferentiableOn ℂ g (ball 0 (9/8)) :=
    fun u hu => (hg' u hu).1.differentiableAt.differentiableWithinAt
  have hb : ‖g w‖ ≤ 34 * M := by
    refine (Complex.borelCaratheodory_zero hM hd
      (fun u hu => (hg' u hu).2.trans_le (h u (mem_ball_zero_iff.mp hu)))
      (by norm_num) hw' hg).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 9/8 - ‖w‖)]
    nlinarith [mul_le_mul_of_nonneg_left hw hM.le]
  have gz := (hg' w hw').2
  rw [hcw] at gz
  have hn : 0 < ‖D.F z‖ := norm_pos_iff.mpr (D.free z (by linarith [hz.1]))
  have hn' : 0 < ‖D.F c‖ := norm_pos_iff.mpr (D.free c (by rw [hc]; norm_num))
  have hm : ‖D.F c‖ ≤ Real.exp (34 * M) * ‖D.F z‖ := by
    have hh : Real.log ‖D.F c‖ ≤ 34 * M + Real.log ‖D.F z‖ := by
      linarith [abs_re_le_norm (g w),neg_le_abs (g w).re]
    have he := Real.exp_le_exp.mpr hh
    rwa [Real.exp_log hn',Real.exp_add,Real.exp_log hn] at he
  have hpc : ‖poleFactor D.pole c‖ ≤ Real.exp U * ‖D.F c‖ := by
    have hx : 1 < c.re := by rw [hc]; norm_num
    have he : 1 ≤ Real.exp U * ‖D.f c‖ := by
      have hlog : 0 ≤ U + Real.log ‖D.f c‖ := by change -U ≤ Real.log ‖D.f c‖ at hl; linarith
      have hh := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_zero,Real.exp_add,Real.exp_log (norm_pos_iff.mpr (D.nonzero c hx))] at hh
    rw [D.normalized c hx,norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) he
  have hp := D.pole_near_center hc hw
  rw [hcw] at hp
  rw [invL,norm_div,div_le_iff₀ hn,Real.exp_add]
  refine hp.trans ?_
  calc
    _ ≤ 3 * (Real.exp U * (Real.exp (34 * M) * ‖D.F z‖)) :=
      mul_le_mul_of_nonneg_left
        (hpc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)) (by norm_num)
    _ = _ := by ring

end SarnakK.Hecke
