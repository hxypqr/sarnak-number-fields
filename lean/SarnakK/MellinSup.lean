module

public import SarnakK.MellinDecay

/-!
# Uniform control of the Mellin cost on a fixed annulus

At the left endpoint the weight x^(σ₀ - 1) decreases, while at the
right endpoint the weight is x. Their sum is bounded by the sum of
the two endpoint maxima. The interval length is taken to be zero
when the annulus is empty.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Set
open scoped ContDiff

theorem stripMass_sup {r R M : ℝ} (hr : 0 < r) {f : ℝ → ℂ}
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (hM : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ M) :
    stripMass f ≤ (r ^ (sigma₀ - 1) + R) * max (R - r) 0 * M := by
  let g (x : ℝ) := envelope f sigma₀ x + envelope f 2 x
  have hz (x : ℝ) (hx : x ∉ Icc r R) : g x = 0 := by
    have hf : f x = 0 := Classical.byContradiction fun h => hx (hs x h)
    simp [g, envelope, hf]
  have hz' (x : ℝ) (hx : x ∉ Ioi 0) : g x = 0 :=
    hz x (fun h => hx (hr.trans_le h.1))
  have he : stripMass f = ∫ x in Icc r R, g x := by
    change (∫ x in Ioi 0, g x) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz',
      setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb (x : ℝ) (hx : x ∈ Icc r R) : ‖g x‖ ≤ (r ^ (sigma₀ - 1) + R) * M := by
    have hp : 0 < x := hr.trans_le hx.1
    have hg : 0 ≤ g x := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hg]
    simp only [g, envelope, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← add_mul]
    have hl : x ^ (sigma₀ - 1) ≤ r ^ (sigma₀ - 1) :=
      Real.rpow_le_rpow_of_nonpos hr hx.1 (by norm_num [sigma₀])
    exact mul_le_mul (add_le_add hl hx.2) (hM x hp) (norm_nonneg _)
      (add_nonneg (Real.rpow_nonneg hr.le _) (hp.le.trans hx.2))
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g) (s := Icc r R)
    isCompact_Icc.measure_lt_top hb
  rw [← he, Real.norm_eq_abs, abs_of_nonneg (stripMass_nonneg f), Real.volume_real_Icc] at h
  exact h.trans_eq (mul_right_comm _ _ _)

theorem mellinCost_sup {r R : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      (∀ x, f x ≠ 0 → x ∈ Icc r R) → ∀ M : ℝ, 0 ≤ M →
      (∀ x : ℝ, 0 < x → ‖f x‖ ≤ M) →
      (∀ x : ℝ, 0 < x → ‖(radial^[4] f) x‖ ≤ M) → mellinCost f ≤ C * M := by
  let W := (r ^ (sigma₀ - 1) + R) * max (R - r) 0
  refine ⟨max 1 (4 * W), le_max_left _ _, ?_⟩
  intro f hf hs M hM h0 h4
  have hs' := (mellin_iterate hr hf hs 4).2.1
  have ha : stripMass f ≤ W * M := stripMass_sup hr hs h0
  have hb : stripMass (radial^[4] f) ≤ W * M := stripMass_sup hr hs' h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (4 * W)) hM)
  unfold mellinCost
  linarith only [ha, hb]

end SarnakK.Hecke
