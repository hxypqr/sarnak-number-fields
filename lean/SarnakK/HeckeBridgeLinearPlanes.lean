module

public import SarnakK.HeckeBridgeSplitBounds

/-!
# Rational sections of the relative weight quotients
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {I : Type} {D : ℕ → Type} [Fintype I] [∀ j, Fintype (D j)]

/-- The input matrix has columns indexed by target coordinates. -/
def evaluateMatrix {J : Type} [Fintype J]
    (A : Matrix I J ℚ) (x : J → ℝ) (a : I) : ℝ := ∑ b, (A a b:ℝ) * x b

structure QuotientFrame {J : Type} [Fintype J] (w : I → ℕ) (v : J → ℕ)
    (A : Matrix I J ℚ) (m : ℕ) (L : SplitFrame I D) : Prop where
  high : ∀ l, ∀ x : I → ℝ, (∀ i, w i ≤ m → x i = 0) → L.read l x = 0
  target : ∀ l, ∀ y : J → ℝ, (∀ a, v a < l → y a = 0) →
    L.read l (evaluateMatrix A y) = 0
  support : ∀ l x i, w i ≠ m → L.write l x i = 0
  tail : ∀ l, m < l → ∀ x, L.write l x = 0
  solve : ∀ l ≤ m, ∃ f : (I → ℝ) →ₗ[ℝ] (J → ℝ),
    (∀ x a, v a < l → f x a = 0) ∧
    ∀ x, (∀ i, w i < m → x i = 0) → L.read l x = 0 →
      ∀ i, w i ≤ m → evaluateMatrix A (f x) i = x i

def LinearPlanes : Prop :=
  ∃ C : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => C (u n))) ∧
    ∀ {I J : Type} [Fintype I] [Fintype J] (b s m : ℕ) (w : I → ℕ) (v : J → ℕ)
      (A : Matrix I J ℚ), Fintype.card I ≤ b → Fintype.card J ≤ b →
      (∀ i j, (A i j).num.natAbs ≤ b) → (∀ i j, (A i j).den ≤ b) →
      ∃ (D : ℕ → Type) (_ : ∀ l, Fintype (D l)) (L : SplitFrame I D),
        L.Controlled s (C b) ∧ QuotientFrame w v A m L

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
