module

public import Mathlib

/-!
# Mellin integration by parts on a compact annulus

Iterating the radial operator on the original weight multiplies its
Mellin transform by successive powers of the negative complex parameter.
No boundary terms occur because the annulus stays away from both ends.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex MeasureTheory Set Filter Topology Function
open scoped ContDiff

open Asymptotics

theorem mellin_positive_support {r R : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (s : ℂ) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  have hi : LocallyIntegrableOn f (Ioi 0) := hf.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have ht : f =O[atTop] (fun x : ℝ => x ^ (-(s.re+1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    have hz : f x = 0 := Classical.byContradiction fun hn => hx.not_ge (hs x hn).2
    simp [hz]
  have hb : f =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(s.re-1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx
    have hz : f x = 0 :=
      Classical.byContradiction fun hn => (show x < r from hx).not_ge (hs x hn).1
    simp [hz]
  exact ⟨mellinConvergent_of_isBigO_rpow hi ht (by linarith) hb (by linarith),
    mellin_differentiableAt_of_isBigO_rpow hi ht (by linarith) hb (by linarith)⟩

def radial (f : ℝ → ℂ) (x : ℝ) := x • deriv f x

variable {r R : ℝ} {f : ℝ → ℂ}

theorem radial_support (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) :
    ∀ x, radial f x ≠ 0 → x ∈ Icc r R := by
  have ht : tsupport f ⊆ Icc r R :=
    closure_minimal (show support f ⊆ Icc r R from fun x hx => hs x hx) isClosed_Icc
  intro x hx
  exact ht (support_deriv_subset (show deriv f x ≠ 0 from
    fun h => hx (by simp [radial,h])))

theorem radial_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f) :=
  contDiff_id.smul (contDiff_infty_iff_deriv.mp hf).2

theorem mellin_radial (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) {z : ℂ} (hz : z ≠ 0) :
    mellin (radial f) z = -z * mellin f z := by
  let A := fun x : ℝ => (x : ℂ) ^ z * f x
  let B := fun x : ℝ => (x : ℂ) ^ (z - 1) • f x
  let C := fun x : ℝ => (x : ℂ) ^ (z - 1) • radial f x
  have hl (x : ℝ) (hx : x < r) : A x = 0 := by
    have h : f x = 0 := Classical.byContradiction fun he => hx.not_ge (hs x he).1
    simp [A,h]
  have ha : ContinuousAt A 0 := by
    refine (show ContinuousAt (fun _ : ℝ => (0 : ℂ)) 0 from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with x hx
    exact hl x hx
  have ht : Tendsto A atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    have h : f x = 0 := Classical.byContradiction fun he => hx.not_ge (hs x he).2
    simp [A,h]
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt A (z * B x + C x) x := by
    have hx' := ne_of_gt (show 0 < x from hx)
    have h := (hasDerivAt_ofReal_cpow_const hx' hz).mul
      ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
    have he : (x : ℂ) ^ z = (x : ℂ) ^ (z - 1) * (x : ℂ) := by
      have h' := Complex.cpow_add (z - 1) 1 (Complex.ofReal_ne_zero.mpr hx')
      rwa [sub_add_cancel, Complex.cpow_one] at h'
    convert h using 1
    simp only [B, C, smul_eq_mul, radial, Complex.real_smul]
    rw [he]
    ring
  have hb : IntegrableOn B (Ioi 0) := (mellin_positive_support hr hf.continuous hs z).1
  have hc : IntegrableOn C (Ioi 0) :=
    (mellin_positive_support hr (radial_smooth hf).continuous (radial_support hs) z).1
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto ha.continuousWithinAt hd
    ((hb.const_mul z).add hc) ht
  rw [integral_add (hb.const_mul z) hc, integral_const_mul, hl 0 hr, sub_self] at hi
  change (∫ x in Ioi 0, C x) = -z * ∫ x in Ioi 0, B x
  rw [neg_mul]
  linear_combination hi

theorem mellin_iterate (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (n : ℕ) :
    ContDiff ℝ ∞ (radial^[n] f) ∧ (∀ x, radial^[n] f x ≠ 0 → x ∈ Icc r R) ∧
    ∀ z : ℂ, z ≠ 0 → mellin (radial^[n] f) z = (-z) ^ n * mellin f z := by
  induction n with
  | zero => exact ⟨hf,hs,fun z _ => by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨radial_smooth ih.1,radial_support ih.2.1,?_⟩
    intro z hz
    rw [mellin_radial hr ih.1 ih.2.1 hz, ih.2.2 z hz, pow_succ']
    ring

end SarnakK.Hecke
