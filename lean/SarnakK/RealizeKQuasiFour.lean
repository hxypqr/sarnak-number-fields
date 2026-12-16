module

public import SarnakK.RealizeKQuasiThree
public import SarnakK.RealizeKStepFamily

/-!
# Simultaneous rank control for the quadratic derivatives at order four

The full derivative family is constructed on Heisenberg groups of
one fixed dimension. This retains the quadruple count without a
selection step in the dimension.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative

theorem order_four_quadratics :
    ∃ c, ∀ k : ℕ, ∃ r, 4+100*(r+1)^2 ≤ (k+2)^c ∧
      ∀ N : ℕ, 0 < N → ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      ((2:ℝ)^k)⁻¹/2 ≤ boxUniformity (positiveInterval N) 4 f →
      ∃ A W, Step.IntegerFamily N f (Quasi.QuadraticWord r)
        ((Step.shiftCost 2 (2^k):ℝ)⁻¹/2) ((budget c k:ℝ)⁻¹) A W := by
  have hs := ((Cost.Small.const 2).add Cost.Small.param).mul (Cost.Small.const 16)
  obtain ⟨c,hc⟩ := Quasi.dyadic_words hs
  refine ⟨c,fun k => ?_⟩
  obtain ⟨r,hr,h⟩ := hc k
  have he : Step.shiftCost 2 (2^k) = 2^((2+k)*16) := by
    rw [pow_mul,pow_add]
    rfl
  refine ⟨r,hr,?_⟩
  intro N hN f hf hu
  let : NeZero N := ⟨hN.ne'⟩
  have hb := budget_two c k
  have hp : 0 < budget c k := by omega
  refine Step.interval_from_lower (by positivity) hf (by positivity) (by simpa using hu) ?_
  intro u hu₁ hu₂
  rw [he] at hu₂
  obtain ⟨w,hw,hh⟩ := h N hN u hu₁ hu₂
  exact ⟨w,hw,fun n _ => hw.1 n,hh⟩

end SarnakK.Hecke.CoordinateInverse
