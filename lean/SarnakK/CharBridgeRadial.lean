module

public import SarnakK.CharBridgeModes

/-! # Differentiating the oscillatory character of the absolute norm -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex Set Filter Topology
open scoped ContDiff

variable {f : ℝ → ℂ} {r R : ℝ}

theorem normOsc_unit (t : ℝ) {x : ℝ} (hx : 0 < x) : ‖normOsc t x‖ = 1 := by
  rw [normOsc,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem twistNorm_smooth (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t : ℝ) :
    ContDiff ℝ ∞ (twistNorm t f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have ha : AnalyticAt ℂ (fun z : ℂ => z ^ ((t : ℂ) * I)) (x : ℂ) :=
      analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr hx)
    have hc : ContDiffAt ℂ ∞ (fun z : ℂ => z ^ ((t : ℂ) * I)) (x : ℂ) := ha.contDiffAt
    have hd : ContDiffAt ℝ ∞ (normOsc t) x :=
      (hc.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt
    exact hd.mul hf.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by linarith : x < r)] with y hy
    have h : f y = 0 := Classical.byContradiction (fun hn => hy.not_ge (hs y hn).1)
    rw [twistNorm,h,mul_zero]

def shiftRadial (t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (t : ℂ) * I * f x + radial f x

theorem shiftRadial_smooth (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (shiftRadial t f) :=
  (contDiff_const.mul hf).add (radial_smooth hf)

theorem shiftRadial_support (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t : ℝ) :
    ∀ x, shiftRadial t f x ≠ 0 → x ∈ Icc r R := by
  intro x hx
  by_contra he
  have ha := not_not.mp (mt (hs x) he)
  have hb := not_not.mp (mt (radial_support hs x) he)
  exact hx (by simp [shiftRadial,ha,hb])

theorem radial_twistNorm (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t : ℝ) :
    radial (twistNorm t f) = twistNorm t (shiftRadial t f) := by
  funext x
  by_cases hx : x = 0
  · subst x
    have h : f 0 = 0 := Classical.byContradiction (fun hn => hr.not_ge (hs _ hn).1)
    simp [twistNorm,radial,shiftRadial,h]
  let z := (t : ℂ) * I
  by_cases hz : z = 0
  · have hzero (g : ℝ → ℂ) : twistNorm t g = g := by
      funext y
      simp [twistNorm,normOsc,show (t : ℂ) * I = 0 from hz]
    rw [hzero,hzero]
    simp [shiftRadial,show (t : ℂ) * I = 0 from hz]
  have hd := (hasDerivAt_ofReal_cpow_const hx hz).mul
    ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
  have he : (x : ℂ) ^ z = (x : ℂ) ^ (z - 1) * (x : ℂ) := by
    have h := Complex.cpow_add (z - 1) 1 (Complex.ofReal_ne_zero.mpr hx)
    rwa [sub_add_cancel,Complex.cpow_one] at h
  change x • deriv ((fun y : ℝ => (y : ℂ)^z) * f) x = (x : ℂ)^z * (z*f x + x • deriv f x)
  rw [hd.deriv,Complex.real_smul,Complex.real_smul,he]
  ring

theorem radial_shiftRadial (hf : ContDiff ℝ ∞ f) (t : ℝ) (k : ℕ) :
    radial^[k] (shiftRadial t f) = shiftRadial t (radial^[k] f) := by
  have hf' : ∀ l : ℕ, ContDiff ℝ ∞ (radial^[l] f) := by
    intro l
    induction l with
    | zero => exact hf
    | succ l ih => rw [Function.iterate_succ_apply']; exact radial_smooth ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' radial k f,ih]
    let g := radial^[k] f
    have hd := (contDiff_infty_iff_deriv.mp (hf' k)).1
    have hd' := (contDiff_infty_iff_deriv.mp (radial_smooth (hf' k))).1
    funext x
    have he := ((hd x).hasDerivAt.const_mul ((t : ℂ) * I)).add (hd' x).hasDerivAt
    change x • deriv ((fun y => (t : ℂ)*I * g y) + radial g) x =
      (t : ℂ)*I * (x • deriv g x) + x • deriv (radial g) x
    unfold g
    rw [he.deriv,Complex.real_smul,Complex.real_smul,Complex.real_smul]
    ring

end SarnakK.Hecke
