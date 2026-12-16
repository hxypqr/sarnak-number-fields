module

public import SarnakK.CharBridgeSmoothCompose
public import SarnakK.CharBridgeSmoothProduct
public import SarnakK.MulDifference

/-! # Uniform multiplicative differences of varying smooth profiles -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set Metric
open scoped Classical ContDiff

variable {V E : Type} [NormedCommRing V] [NormedAlgebra ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PolySmooth.mulStep_bound [FiniteDimensional ℝ V] {f : ℕ → V → E}
    (hf : PolySmooth f) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ u : ℕ, ∀ a x : V, ‖a - 1‖ ≤ 2 → ‖x‖ ≤ R →
      ‖(mulStep a)^[k] (f u) x‖ ≤ (C*((u:ℝ)+1)^m) * ‖a - 1‖ ^ k := by
  induction k generalizing V R with
  | zero =>
    obtain ⟨C,hC,m,h⟩ := hf.bound R hR 0
    refine ⟨C,zero_le_one.trans hC,m,fun u a x _ hx => ?_⟩
    simpa only [Function.iterate_zero_apply,pow_zero,mul_one,norm_iteratedFDeriv_zero]
      using h u 0 le_rfl x hx
  | succ k ih =>
    let F (u : ℕ) (p : V × V) := fderiv ℝ (f u) p.1 p.2
    have hF : PolySmooth F :=
      (hf.fderiv_fam.comp_fixed contDiff_fst).eval (PolySmooth.fixed contDiff_snd)
    let S := max (3 * R) 1
    have hS : 1 ≤ S := le_max_right _ _
    have hSR : 3 * R ≤ S := le_max_left _ _
    obtain ⟨C,hC,m,h⟩ := ih (V := V × V) hF (zero_le_one.trans hS)
    refine ⟨C * R,mul_nonneg hC hR,m,?_⟩
    intro u a x ha hx
    let D := C*((u:ℝ)+1)^m
    have hD : 0 ≤ D := by unfold D; positivity
    let g := (mulStep a)^[k] (f u)
    have hg : Differentiable ℝ g := (mulStep_smooth (f u) (hf.smooth u) a k).differentiable (by simp)
    have he : ‖(a,a) - 1‖ = ‖a - 1‖ := by
      change max ‖a - 1‖ ‖a - 1‖ = ‖a - 1‖
      exact max_self _
    have hb (z : V) (hz : z ∈ closedBall (0 : V) S) :
        ‖fderiv ℝ g z‖ ≤ D * ‖a - 1‖ ^ k := by
      rw [mem_closedBall,dist_zero_right] at hz
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
      intro w hw
      have hm : ‖(z,w)‖ ≤ S := by
        rw [Prod.norm_mk]
        exact max_le hz (hw.le.trans hS)
      have ht := h u (a,a) (z,w) (he.trans_le ha) hm
      rw [he] at ht
      rw [show g = (mulStep a)^[k] (f u) from rfl,mulStep_fderiv (f u) (hf.smooth u)]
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
      ‖g (a * x) - g x‖ ≤ D * ‖a - 1‖ ^ k * ‖a * x - x‖ := hmv
      _ ≤ D * ‖a - 1‖ ^ k * (‖a - 1‖ * R) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by rw [pow_succ]; unfold D; ring

end SarnakK.Hecke
