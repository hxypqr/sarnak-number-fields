module

public import SarnakK.CharBridgeInverse

/-! # Polynomial strip control for the Liouville twist -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Set IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def inverseDegree (C : ℝ) := ⌈34 * C⌉₊

def inverseCost (U : ℝ) := 3 * Real.exp (U + 34 * (U + 1))

theorem inverseCost_pos (U : ℝ) : 0 < inverseCost U := by unfold inverseCost; positivity

theorem DiskGrowth.inverse_bound {D : Regularized χ} {B T C U : ℝ}
    (hg : DiskGrowth D B T C) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hcenter : ∀ c : ℂ, c.re = 2 → -U ≤ Real.log ‖D.f c‖)
    {z : ℂ} (hz : z.re ∈ Icc (15/16) 2) :
    ‖D.invL z‖ ≤ inverseCost U * (B * T)^inverseDegree C *
      (1 + |z.im|)^inverseDegree C := by
  let c : ℂ := ⟨2,z.im⟩
  let A := B * (T + |z.im|)
  have hc : c.re = 2 := rfl
  have hb : 0 < B := by linarith
  have ht : 0 < T := by linarith
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hB
    (le_add_of_le_of_nonneg hT (abs_nonneg _))
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hl := hcenter c hc
  have hlo := hl.trans (Real.log_le_log
    (norm_pos_iff.mpr (D.nonzero c (by rw [hc]; norm_num))) (D.norm_lower c hc.ge))
  have hm : 0 < C * Real.log A + (U + 1) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC (Real.log_nonneg hA)) (by linarith)
  have h (u : ℂ) (hu : ‖u‖ < 9/8) :
      Real.log ‖D.F (c+u)‖ - Real.log ‖D.F c‖ ≤ C * Real.log A + (U + 1) := by
    have hs : 7 / 8 < (c+u).re := by
      rw [add_re,hc]
      linarith [Complex.abs_re_le_norm u,neg_le_abs u.re]
    have hup : Real.log ‖D.F (c+u)‖ ≤ Real.log (A ^ C) :=
      Real.log_le_log (norm_pos_iff.mpr (D.free _ hs)) (hg z.im u hu)
    rw [Real.log_rpow ha] at hup
    linarith
  refine (D.disk_inverse hz hm hl h).trans ?_
  have hp : A ^ (34 * C) ≤ (B*T)^inverseDegree C * (1 + |z.im|)^inverseDegree C := by
    refine (Real.rpow_le_rpow_of_exponent_le hA (Nat.le_ceil (34*C))).trans ?_
    rw [Real.rpow_natCast,← mul_pow]
    refine pow_le_pow_left₀ ha.le ?_ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_right hT (abs_nonneg z.im)]) hb.le
  rw [show U + 34 * (C * Real.log A + (U + 1)) =
        U + 34 * (U + 1) + Real.log A * (34 * C) by ring, Real.exp_add,
    ← Real.rpow_def_of_pos ha, ← mul_assoc, mul_assoc (inverseCost U)]
  exact mul_le_mul_of_nonneg_left hp (inverseCost_pos U).le

theorem DiskGrowth.signed_bound {D : Regularized χ} {B T C U : ℝ}
    (hg : DiskGrowth D B T C) (H : Hypothesis K) (hB : 1 ≤ B) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hcenter : ∀ c : ℂ, c.re = 2 → -U ≤ Real.log ‖D.f c‖)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {z : ℂ} (hz : z.re ∈ Icc (15/16) 2) :
    ‖D.signedSeries S z‖ ≤
      ((2:ℝ)^S.card * squareMajorant K * inverseCost U * (B * T)^inverseDegree C) *
      (1 + |z.im|)^inverseDegree C := by
  rw [Regularized.signedSeries,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul (removeFactors_le χ S (by linarith [hz.1] : 0 ≤ z.re))
    (squareSeries_bound H χ (by linarith [hz.1])) (norm_nonneg _) (by positivity))
    (hg.inverse_bound hB hT hC hU hcenter hz) (norm_nonneg _)
    (mul_nonneg (by positivity) (squareMajorant_nonneg K))).trans_eq ?_
  ring

end SarnakK.Hecke
