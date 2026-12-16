module

public import Mathlib

/-!
# Smooth curves of continuous functions on a compact space

Joint continuity of the pointwise derivatives makes them continuous
in the uniform norm. Integrate the proposed derivative in the Banach
space and evaluate at each point to recover the original curve.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

theorem compactCurve_hasDerivAt (f v : ℝ → C(A, ℂ))
    (hc : Continuous (fun p : ℝ × A => v p.1 p.2))
    (hd : ∀ t a, HasDerivAt (fun x => f x a) (v t a) t) (t : ℝ) :
    HasDerivAt f (v t) t := by
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry v hc
  have h (x : ℝ) : (∫ s in (0 : ℝ)..x, v s) = f x - f 0 := by
    apply ContinuousMap.ext
    intro a
    let ev : C(A, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ a
    have hi : IntervalIntegrable v volume 0 x := hv.intervalIntegrable _ _
    change ev (∫ s in (0 : ℝ)..x, v s) = f x a - f 0 a
    rw [← ev.intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => f s a) (f' := fun s => ev (v s))
      (fun s _ => hd s a) ((ev.continuous.comp hv).intervalIntegrable _ _)
  have he : f = fun x => (∫ s in (0 : ℝ)..x, v s) + f 0 := by
    funext x
    rw [h,sub_add_cancel]
  rw [he]
  exact (hv.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (f 0)

variable (g : ℕ → ℝ → C(A, ℂ))
    (hc : ∀ k, Continuous (fun p : ℝ × A => g k p.1 p.2))
    (hd : ∀ k t a, HasDerivAt (fun x => g k x a) (g (k+1) t a) t)

include hc hd in
theorem compactCurve_iteratedDeriv (k : ℕ) : iteratedDeriv k (g 0) = g k := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (compactCurve_hasDerivAt (g k) (g (k+1)) (hc (k+1)) (hd k) t).deriv

include hc hd in
theorem compactCurve_smooth : ContDiff ℝ ∞ (g 0) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro k _
    rw [compactCurve_iteratedDeriv g hc hd k]
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hc k)
  · intro k _
    rw [compactCurve_iteratedDeriv g hc hd k]
    exact fun t => (compactCurve_hasDerivAt (g k) (g (k+1)) (hc (k+1)) (hd k) t).differentiableAt

end SarnakK.Hecke
