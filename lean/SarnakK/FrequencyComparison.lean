module

public import SarnakK.FrequencyKernel

/-!
# The bounded part and the operator error

The frequency weights may be cut at the integrable main envelope.
A second majorant with diagonal transform controls the excess by
orthogonality. All constants use the original vertex measure.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators Classical

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype V]
    {K : Ω → V → V → ℝ} {ρ b w : Ω → ℝ}

theorem kernel_error (h : PositiveSystem μ K)
    {m δ W : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hr : Integrable ρ μ) (hw : Integrable w μ)
    (hp : ∀ ξ, 0 ≤ ρ ξ) (hle : ∀ ξ, ρ ξ ≤ δ * w ξ)
    (hd : ∀ x, kernel μ K w x x ≤ W)
    (ho : ∀ x y, x ≠ y → kernel μ K w x y = 0)
    (f : V → ℝ) :
    |m * ∑ x, f x * RobustSet.step m (kernel μ K ρ) f x| ≤
      m * δ * W * (m * ∑ x, f x ^ 2) := by
  have hl := quad_nonneg h hr hp f
  have hu := (quad_domination h hr hw hle f).trans
    (mul_le_mul_of_nonneg_left (diagonal_quad _ hd ho f) hδ)
  rw [weighted_quad, abs_of_nonneg (mul_nonneg hm (mul_nonneg hm hl))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hm) hm).trans_eq ?_
  ring

theorem subtract_envelope (h : PositiveSystem μ K)
    (hr : Integrable ρ μ) (hb : Integrable b μ)
    (hp : ∀ ξ, 0 ≤ ρ ξ) (hmain : ∀ ξ, 0 ≤ b ξ) (x y : V) :
    kernel μ K ρ x y ≤ (∫ ξ, b ξ ∂μ) +
      kernel μ K (fun ξ => ρ ξ - min (ρ ξ) (b ξ)) x y := by
  let a : Ω → ℝ := fun ξ => min (ρ ξ) (b ξ)
  have ha : Integrable a μ := hr.inf hb
  have he : kernel μ K (fun ξ => ρ ξ - min (ρ ξ) (b ξ)) x y =
      kernel μ K ρ x y - kernel μ K a x y := by
    unfold kernel
    simp_rw [sub_mul]
    exact integral_sub (entry_integrable h hr x y) (entry_integrable h ha x y)
  have hu : kernel μ K a x y ≤ ∫ ξ, b ξ ∂μ := by
    refine integral_mono (entry_integrable h ha x y) hb ?_
    intro ξ
    exact (mul_le_of_le_one_right (le_min (hp ξ) (hmain ξ))
      ((le_abs_self _).trans (h.bound ξ x y))).trans (min_le_right _ _)
  rw [he]
  linarith only [hu]

/-- No spectral property of T is assumed. Its entrywise domination by
an integrated positive system and the transform of the second envelope
give the required quadratic form estimate. -/
theorem frequency_comparison (h : PositiveSystem μ K) {m δ W C : ℝ}
    (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hr : Integrable ρ μ) (hb : Integrable b μ) (hw : Integrable w μ)
    (hp : ∀ ξ, 0 ≤ ρ ξ) (hmain : ∀ ξ, 0 ≤ b ξ) (hwpos : ∀ ξ, 0 ≤ w ξ)
    (hle : ∀ ξ, ρ ξ ≤ b ξ + δ * w ξ) (hC : (∫ ξ, b ξ ∂μ) ≤ C)
    (hd : ∀ x, kernel μ K w x x ≤ W)
    (ho : ∀ x y, x ≠ y → kernel μ K w x y = 0)
    (T : V → V → ℝ) (hT : ∀ x y, T x y ≤ kernel μ K ρ x y) :
    ∃ E : V → V → ℝ, (∀ x y, T x y ≤ C + E x y) ∧
      (∀ f : V → ℝ, |m * ∑ x, f x * RobustSet.step m E f x| ≤
        m * δ * W * (m * ∑ x, f x ^ 2)) := by
  let r : Ω → ℝ := fun ξ => ρ ξ - min (ρ ξ) (b ξ)
  have hi : Integrable r μ := hr.sub (hr.inf hb)
  have hl (ξ : Ω) : r ξ ≤ δ * w ξ := by
    unfold r
    rw [sub_le_iff_le_add, add_min]
    exact le_min (le_add_of_nonneg_left (mul_nonneg hδ (hwpos ξ)))
      (by rw [add_comm]; exact hle ξ)
  refine ⟨kernel μ K r,?_,kernel_error h hm hδ hi hw
    (fun _ => sub_nonneg.mpr (min_le_left _ _)) hl hd ho⟩
  exact fun x y => (hT x y).trans ((subtract_envelope h hr hb hp hmain x y).trans
    (add_le_add hC le_rfl))

end SarnakK.Frequency
