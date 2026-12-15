module

public import SarnakK.RobustPaths

/-!
# Integrating positive frequency kernels

This argument takes a measure on frequencies. Sums over finite or
integral characters and integration over real parameters can therefore
be used in the same comparison. The vertex set remains finite.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators Classical

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def kernel (μ : Measure Ω) (K : Ω → V → V → ℝ) (r : Ω → ℝ) (x y : V) : ℝ :=
  ∫ w, r w * K w x y ∂μ

variable [Fintype V]

def quad (T : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * f y * T x y

structure PositiveSystem (μ : Measure Ω) (K : Ω → V → V → ℝ) : Prop where
  meas : ∀ x y, AEStronglyMeasurable (fun w => K w x y) μ
  bound : ∀ w x y, |K w x y| ≤ 1
  pos : ∀ w, ∀ f : V → ℝ, 0 ≤ quad (K w) f

variable {K : Ω → V → V → ℝ} {r s : Ω → ℝ}

theorem entry_integrable (h : PositiveSystem μ K) (hr : Integrable r μ) (x y : V) :
    Integrable (fun w => r w * K w x y) μ := by
  refine hr.norm.mono' (hr.aestronglyMeasurable.mul (h.meas x y)) ?_
  exact Filter.Eventually.of_forall fun w => by
    rw [norm_mul, Real.norm_eq_abs (K w x y)]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.bound w x y)

theorem quad_integrable (h : PositiveSystem μ K) (hr : Integrable r μ) (f : V → ℝ) :
    Integrable (fun w => r w * quad (K w) f) μ := by
  simp only [quad, Finset.mul_sum]
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
  simp_rw [mul_left_comm _ (f x * f y)]
  exact (entry_integrable h hr x y).const_mul _

theorem quad_kernel (h : PositiveSystem μ K) (hr : Integrable r μ) (f : V → ℝ) :
    quad (kernel μ K r) f = ∫ w, r w * quad (K w) f ∂μ := by
  have he (w : Ω) : r w * quad (K w) f =
      ∑ x, ∑ y, f x * f y * (r w * K w x y) := by
    simp only [quad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      mul_left_comm (r w) (f x * f y) (K w x y)
  have hi (x y : V) : Integrable (fun w => f x * f y * (r w * K w x y)) μ :=
    (entry_integrable h hr x y).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  exact Finset.sum_congr rfl fun y _ => (integral_const_mul (f x * f y)
    (fun w => r w * K w x y)).symm

theorem quad_nonneg (h : PositiveSystem μ K) (hr : Integrable r μ)
    (hp : ∀ w, 0 ≤ r w) (f : V → ℝ) : 0 ≤ quad (kernel μ K r) f := by
  rw [quad_kernel h hr]
  exact integral_nonneg fun w => mul_nonneg (hp w) (h.pos w f)

theorem quad_domination (h : PositiveSystem μ K) (hr : Integrable r μ)
    (hs : Integrable s μ) {δ : ℝ} (hle : ∀ w, r w ≤ δ * s w) (f : V → ℝ) :
    quad (kernel μ K r) f ≤ δ * quad (kernel μ K s) f := by
  rw [quad_kernel h hr, quad_kernel h hs, ← integral_const_mul]
  refine integral_mono (quad_integrable h hr f) ((quad_integrable h hs f).const_mul δ) ?_
  intro w
  exact (mul_le_mul_of_nonneg_right (hle w) (h.pos w f)).trans_eq (mul_assoc _ _ _)

theorem weighted_quad (m : ℝ) (T : V → V → ℝ) (f : V → ℝ) :
    m * (∑ x, f x * RobustSet.step m T f x) = m * (m * quad T f) := by
  simp only [RobustSet.step, quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem diagonal_quad (T : V → V → ℝ) {W : ℝ} (hd : ∀ x, T x x ≤ W)
    (ho : ∀ x y, x ≠ y → T x y = 0) (f : V → ℝ) :
    quad T f ≤ W * ∑ x, f x ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [← sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd x) (sq_nonneg _)
  · intro y _ hy
    rw [ho x y (Ne.symm hy), mul_zero]
  · simp

end SarnakK.Frequency
