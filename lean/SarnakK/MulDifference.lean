module

public import Mathlib

/-!
# Multiplicative differences on a finite-dimensional algebra

Differentiating a dilation difference at z in direction w dilates both
arguments of the tangent map by the same factor. This keeps the order
of the difference intact. A uniform estimate on unit tangent vectors
then gives the next power of the displacement by the mean value theorem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Metric
open scoped ContDiff

def mulStep {V E : Type*} [Mul V] [Sub E] (a : V) (f : V → E) (x : V) : E :=
  f (a * x) - f x

variable {V E : Type*} [NormedCommRing V] [NormedAlgebra ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mulStep_smooth (f : V → E) (hf : ContDiff ℝ ∞ f) (a : V) (k : ℕ) :
    ContDiff ℝ ∞ ((mulStep a)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (ContinuousLinearMap.mul ℝ V a).contDiff).sub ih

theorem mulStep_fderiv (f : V → E) (hf : ContDiff ℝ ∞ f) (a : V) (k : ℕ) (z w : V) :
    fderiv ℝ ((mulStep a)^[k] f) z w =
      (mulStep (a,a))^[k] (fun p : V × V => fderiv ℝ f p.1 p.2) (z,w) := by
  induction k generalizing z w with
  | zero => rfl
  | succ k ih =>
    let g := (mulStep a)^[k] f
    let L := ContinuousLinearMap.mul ℝ V a
    have hg : Differentiable ℝ g := (mulStep_smooth f hf a k).differentiable (by simp)
    have hd : HasFDerivAt (mulStep a g)
        ((fderiv ℝ g (L z)).comp L - fderiv ℝ g z) z :=
      ((hg (L z)).hasFDerivAt.comp z L.hasFDerivAt).sub (hg z).hasFDerivAt
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change fderiv ℝ (mulStep a g) z w = _
    rw [hd.fderiv]
    exact congrArg₂ (· - ·) (ih (a * z) (a * w)) (ih z w)

theorem mulStep_bound [FiniteDimensional ℝ V] (f : V → E) (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x : V, ‖a - 1‖ ≤ 2 → ‖x‖ ≤ R →
      ‖(mulStep a)^[k] f x‖ ≤ C * ‖a - 1‖ ^ k := by
  induction k generalizing V R with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨max C 0,le_max_right _ _,fun a x _ hx => ?_⟩
    rw [pow_zero,mul_one]
    exact (hC x (by rwa [mem_closedBall,dist_zero_right])).trans (le_max_left _ _)
  | succ k ih =>
    let F (p : V × V) := fderiv ℝ f p.1 p.2
    have hF : ContDiff ℝ ∞ F := hf.contDiff_fderiv_apply (by simp)
    let S := max (3 * R) 1
    have hS : 1 ≤ S := le_max_right _ _
    have hSR : 3 * R ≤ S := le_max_left _ _
    obtain ⟨C,hC,h⟩ := ih (V := V × V) F hF (zero_le_one.trans hS)
    refine ⟨C * R,mul_nonneg hC hR,?_⟩
    intro a x ha hx
    let g := (mulStep a)^[k] f
    have hg : Differentiable ℝ g := (mulStep_smooth f hf a k).differentiable (by simp)
    have he : ‖(a,a) - 1‖ = ‖a - 1‖ := by
      change max ‖a - 1‖ ‖a - 1‖ = ‖a - 1‖
      exact max_self _
    have hb (z : V) (hz : z ∈ closedBall (0 : V) S) :
        ‖fderiv ℝ g z‖ ≤ C * ‖a - 1‖ ^ k := by
      rw [mem_closedBall,dist_zero_right] at hz
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
      intro w hw
      have hm : ‖(z,w)‖ ≤ S := by
        rw [Prod.norm_mk]
        exact max_le hz (hw.le.trans hS)
      have ht := h (a,a) (z,w) (he.trans_le ha) hm
      rw [he] at ht
      rw [show g = (mulStep a)^[k] f from rfl,mulStep_fderiv f hf]
      exact ht
    have hd : ‖a * x - x‖ ≤ ‖a - 1‖ * R := by
      rw [show a * x - x = (a - 1) * x by rw [sub_mul,one_mul]]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have hx' : x ∈ closedBall (0 : V) S := by
      rw [mem_closedBall,dist_zero_right]
      linarith
    have hy : a * x ∈ closedBall (0 : V) S := by
      rw [mem_closedBall,dist_zero_right]
      have ht := norm_add_le (a * x - x) x
      rw [sub_add_cancel] at ht
      linarith [mul_le_mul_of_nonneg_right ha hR]
    have hmv := (convex_closedBall (0 : V) S).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg z) hb hx' hy
    rw [Function.iterate_succ_apply']
    calc
      ‖g (a * x) - g x‖ ≤ C * ‖a - 1‖ ^ k * ‖a * x - x‖ := hmv
      _ ≤ C * ‖a - 1‖ ^ k * (‖a - 1‖ * R) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by rw [pow_succ]; ring

end SarnakK.Hecke
