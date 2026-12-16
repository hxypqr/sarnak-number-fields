module

public import SarnakK.PlaneKCircle

/-!
# The multivariate Weyl estimate needed for a scalar comparison
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open NumberField OrdinaryLaw Filter
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)

def CubeWeyl (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ p : ℕ, ∀ᶠ D : ℕ in atTop, ∀ {l : ℕ} {P : MvPolynomial J ℝ},
    D^p ≤ l → P.totalDegree ≤ s →
    ((D^10:ℕ):ℝ)⁻¹ < ‖𝔼 t : ↥(cube e l),
      (Circle.exp (2*Real.pi*(MvPolynomial.eval (rawTime e t.val) P)):ℂ)‖ →
    ∃ (N : ℕ) (Q : MvPolynomial J ℤ), 0 < N ∧ N ≤ D^p ∧ Q.totalDegree ≤ s ∧
      ∀ x : J → ℝ, ‖x‖ ≤ l → |(N:ℝ)*MvPolynomial.eval x P -
        MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x Q| ≤ ((D^p:ℕ):ℝ)

end SarnakK.PrimeTransfer.MarkGraph
