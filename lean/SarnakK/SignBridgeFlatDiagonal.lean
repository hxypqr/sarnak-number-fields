module

public import SarnakK.SignBridgeLiftAccessible

/-!
# The spectral comparison on an arbitrary vertex subset
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

/-- No symmetry is required for this diagonal estimate. -/
theorem diagonal {X : Type} [Fintype X] {m ε : ℝ} (hm : 0 ≤ m)
    (T E : X → X → ℝ) (hdom : ∀ x y, T x y ≤ C + E x y)
    (he : ∀ f : X → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (B : Finset X) :
    m * ∑ x, m * ∑ y, onSet T B x y ≤
      C*(m*B.card)^2 + ε*(m*B.card) := by
  have h₁ : (m * ∑ x, ind B x * step m E (ind B) x) =
      m * ∑ x ∈ B, m * ∑ y ∈ B, E x y := by
    simp [step,ind,mul_ite,ite_mul]
  have h₂ : (m * ∑ x, ind B x^2) = m*B.card := by
    have hh (x : X) : ind B x ^ 2 = ind B x := by unfold ind; split <;> simp
    simp only [hh]
    simp [ind]
  have hs : (m * ∑ x, m * ∑ y, onSet T B x y) =
      m * ∑ x ∈ B, m * ∑ y ∈ B, T x y := by
    simp [onSet,ite_and,mul_ite]
  have h := (abs_le.mp (he (ind B))).2
  rw [h₁,h₂] at h
  rw [hs]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hdom x y) hm) hm) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_add]
  linarith only [h]

theorem edge_box (hY : 0 < Y) (D : EdgeData μ I G Y N C W e)
    (hs : H ⊆ G) (B : Finset ↥A) :
    (1/Y)*(1/Y)*(Y/N^2)*((induced H SimLift.projected (B.image Subtype.val)).card:ℝ)
      ≤ C*(1/Y*B.card)^2 + ((1/Y)*(2*e^2)*W)*(1/Y*B.card) := by
  obtain ⟨F,hF,hF'⟩ := edge_comparison hY D
  have ht := diagonal (by positivity : 0 ≤ 1/Y)
    (labelKernel H SimLift.projected A Y N) (fun x y => F x.val y.val)
    (fun x y => (SimLift.kernel_mono SimLift.projected A hs hY N x y).trans
      (hF _ x.property _ y.property)) hF' B
  have hg := (SimLift.induced_vertices H (B.image Subtype.val)).weaken (SimLift.image_sub B)
  rw [← SimLift.kernel_induced,← Finset.mul_sum,SimLift.kernel_sum,hg.induced_eq] at ht
  simpa only [mul_assoc] using ht

end SarnakK.Flatten
