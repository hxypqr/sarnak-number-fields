module

public import SarnakK.HeckeDistant
public import SarnakK.HeckeGrowth

/-! # A uniform lower bound on the vertical line at two -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set

variable {K : Type} [Field K] [NumberField K]

private theorem log_motion {f b : ℝ → ℂ} {a C : ℝ} (ha : 2 ≤ a)
    (hf : ∀ x, 2 ≤ x → HasDerivAt f (b x) x)
    (hne : ∀ x, 2 ≤ x → f x ≠ 0)
    (hb : ∀ x, 2 ≤ x → ‖b x / f x‖ ≤ C) :
    Real.log ‖f a‖ - Real.log ‖f 2‖ ≤ C * (a-2) := by
  let l := fun x => Real.log (‖f x‖ ^ 2)
  let d := fun x => 2 * inner ℝ (f x) (b x) / ‖f x‖ ^ 2
  have hd (x) (hx : 2 ≤ x) : HasDerivAt l (d x) x :=
    (hf x hx).norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x hx)))
  have hbound (x) (hx : 2 ≤ x) : ‖d x‖ ≤ 2*C := by
    have hp : 0 < ‖f x‖ := norm_pos_iff.mpr (hne x hx)
    have h := hb x hx
    rw [norm_div, div_le_iff₀ hp] at h
    unfold d
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos zero_lt_two,
      show |‖f x‖ ^ 2| = ‖f x‖ ^ 2 from abs_of_nonneg (sq_nonneg ‖f x‖),
      div_le_iff₀ (pow_pos hp _)]
    calc
      _ ≤ 2 * (‖f x‖ * (C * ‖f x‖)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left h hp.le)) zero_le_two
      _ = _ := by ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 2) (b := a)
    (f := l) (f' := d) (C := 2*C) (fun x hx => (hd x hx.1).hasDerivWithinAt)
    (fun x hx => hbound x hx.1) a (right_mem_Icc.mpr ha)
  rw [Real.norm_eq_abs] at hm
  have he := (le_abs_self _).trans hm
  unfold l at he
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  linarith

theorem center_log_lower (H : Hypothesis K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ χ : HeckeCharacter K, ∀ D : Regularized χ,
      ∀ c : ℂ, c.re = 2 → -A ≤ Real.log ‖D.f c‖ := by
  obtain ⟨C,hC,hC'⟩ := far_log_bound H
  obtain ⟨a,ha,ha'⟩ := distant_line H
  refine ⟨C * (a-2) + |Real.log (1/2)|,
    add_nonneg (mul_nonneg hC (sub_nonneg.mpr ha)) (abs_nonneg _),?_⟩
  intro χ D c hc
  let z := fun x : ℝ => (x : ℂ) + c.im * Complex.I
  have hz (x : ℝ) : (z x).re = x := by simp [z]
  have hc' : z 2 = c := by apply Complex.ext <;> simp [z,hc]
  let f := fun x => D.f (z x)
  let b := fun x => deriv D.f (z x)
  have hr (x : ℝ) (hx : 2 ≤ x) : 1 < (z x).re := by rw [hz]; linarith
  have hf (x : ℝ) (hx : 2 ≤ x) : HasDerivAt f (b x) x := by
    have hzx : HasDerivAt z 1 x := by
      simpa only [z, Complex.ofReal_one] using
        ((hasDerivAt_id' x).ofReal_comp.add_const ((c.im : ℂ) * Complex.I))
    simpa only [f, b, Function.comp_def, mul_one] using
      (D.diff (z x) (hr x hx)).hasDerivAt.comp x hzx
  have hne (x : ℝ) (hx : 2 ≤ x) : f x ≠ 0 := D.nonzero _ (hr x hx)
  have hb (x : ℝ) (hx : 2 ≤ x) : ‖b x / f x‖ ≤ C :=
    hC' χ D (z x) (by rw [hz]; exact hx)
  have hm := log_motion ha hf hne hb
  have hfar : 1/2 ≤ ‖f a‖ := ha' χ D (z a) (hz a)
  have hl := Real.log_le_log (show (0 : ℝ) < 1/2 by norm_num) hfar
  rw [← hc']
  change -(C * (a-2) + |Real.log (1/2)|) ≤ Real.log ‖f 2‖
  linarith [neg_le_abs (Real.log (1/2))]

theorem strip_of_disk_growth (H : Hypothesis K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ χ : HeckeCharacter K, ∀ D : Regularized χ,
      ∀ B T C : ℝ, 1 ≤ B → 1 ≤ T → 0 ≤ C → DiskGrowth D B T C →
        StripControl D B T (180000 * (C + U + 1)) := by
  obtain ⟨U,hU,hl⟩ := center_log_lower H
  exact ⟨U,hU,fun χ D _ _ _ hB hT hC hg => hg.control hB hT hC hU (hl χ D)⟩

end SarnakK.Hecke
