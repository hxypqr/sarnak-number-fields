module

public import SarnakK.HeckeDisk
public import SarnakK.HeckeShiftBound
public import SarnakK.PoleClassification

/-!
# From an upper bound in the conductor aspect to strip control

The center condition is on the original Dirichlet series. Its lower
bound transfers to the pole-cleared function by normalization. The
upper bound on the disk is a separate analytic hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def DiskGrowth (D : Regularized χ) (B T C : ℝ) : Prop :=
  ∀ y : ℝ, ∀ u : ℂ, ‖u‖ < 9/8 →
    ‖D.F (⟨2,y⟩ + u)‖ ≤ (B * (T + |y|)) ^ C

theorem DiskGrowth.control {D : Regularized χ} {B T C U : ℝ}
    (hg : DiskGrowth D B T C) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hcenter : ∀ c : ℂ, c.re = 2 → -U ≤ Real.log ‖D.f c‖) :
    StripControl D B T (180000 * (C + U + 1)) := by
  intro z hz
  let c : ℂ := ⟨2,z.im⟩
  have hc : c.re = 2 := rfl
  have hlow : -U ≤ Real.log ‖D.F c‖ :=
    (hcenter c hc).trans (Real.log_le_log
      (norm_pos_iff.mpr (D.nonzero c (by rw [hc]; norm_num))) (D.norm_lower c hc.ge))
  have hp : 0 < B * (T + |z.im|) := by
    have hb : 0 < B := by linarith
    have ht : 0 < T := by linarith
    positivity
  have hL : 1 ≤ logWeight B T z.im := le_add_of_nonneg_right (sq_nonneg _)
  have hm : 0 < (C + U + 1) * logWeight B T z.im :=
    mul_pos (by linarith) (by linarith)
  rw [mul_assoc]
  refine D.disk_log hz hm ?_
  intro u hu
  have hs : 7 / 8 < (c+u).re := by
    rw [add_re,hc]
    linarith [Complex.abs_re_le_norm u, neg_le_abs u.re]
  have hup := Real.log_le_log (norm_pos_iff.mpr (D.free (c+u) hs)) (hg z.im u hu)
  rw [Real.log_rpow hp] at hup
  have hlog : Real.log (B * (T + |z.im|)) ≤ logWeight B T z.im := by
    unfold logWeight
    nlinarith [sq_nonneg (Real.log (B * (T + |z.im|)) - 1/2)]
  change Real.log ‖D.F (c + u)‖ - Real.log ‖D.F c‖ ≤ _
  nlinarith only [hup,hlow,hL,mul_le_mul_of_nonneg_left hlog hC,
    mul_le_mul_of_nonneg_left hL hU]

end SarnakK.Hecke
