module

public import SarnakK.HeckeBridgeHit

/-!
# Quantitative descent data for a family of kernel problems

The original index is kept separate from the complexity parameter.
The central quotient and the finite list of alternatives may increase
the complexity, but their ranks must decrease.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.LiftProblem
open NumberField Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

structure KernelClass (e : Coordinates K) where
  holds : ∀ {P : Finset (𝓞 K)} {N : ℕ}, LiftProblem (cubeClasses e P N) → ℕ → ℕ → Prop
  mono : ∀ {P : Finset (𝓞 K)} {N : ℕ} {p : LiftProblem (cubeClasses e P N)}
    {n u v}, holds p n u → u ≤ v → holds p n v
  controlled : ∀ {P : Finset (𝓞 K)} {N : ℕ} {p : LiftProblem (cubeClasses e P N)}
    {n u}, holds p n u → p.Controlled u
  terminal : ∀ {P : Finset (𝓞 K)} {N : ℕ} {p : LiftProblem (cubeClasses e P N)}
    {n u}, holds p n u → p.rank = 0 → p.UniqueRow

namespace KernelClass

variable {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {h : ℕ}

structure Factor (C : KernelClass e) (i h : ℕ) (p : LiftProblem (cubeClasses e P (2^i*h)))
    (n u v L : ℕ) where
  quotient : LiftProblem (cubeClasses e P (2^i*h))
  center : Central p quotient
  lip : center.L ≤ u
  down : C.holds quotient n v
  count : ℕ
  card : count ≤ v
  family : Fin count → LiftProblem (cubeClasses e P (2^i*h))
  smaller : ∀ j, (family j).rank < p.rank
  child : ∀ j, C.holds (family j) n v
  exceptional : ∀ d, PrimeAlphabet P d → Prop
  budget : density (ratio K i) exceptional ≤ (u:ℝ)⁻¹
  factor : ∀ d r, ¬ exceptional d r →
    ∀ F ∈ p.tests, ∀ y ∈ p.rows d r, center.hit u L F y →
      ∃ j, PullsFrom p (family j) F y

def Descent (C : KernelClass e) (A : BallSupply K) : Prop :=
  ∀ u D : ℕ → ℕ, TowerBound u → TowerBound D → (∀ n, 0 < u n) →
    ∃ v t : ℕ → ℕ, TowerBound v ∧ TowerBound t ∧ ∀ n i : ℕ, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h L : ℕ},
      A.Cell i ξ c P → SideRange i h → WindowScale e P i h (8*u n) (D n) (t n) L →
      ∀ p : LiftProblem (cubeClasses e P (2^i*h)), C.holds p n (u n) → 0 < p.rank →
        Nonempty (C.Factor i h p n (8*u n) (v n) L)

end KernelClass
end SarnakK.PrimeTransfer.MarkWave.LiftProblem
