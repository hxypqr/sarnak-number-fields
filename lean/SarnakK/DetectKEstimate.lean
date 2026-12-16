module

public import SarnakK.DetectKRealize

/-!
# Central factorization over an integer parameter lattice

This is the specialization of Theorem 5.4 of Leng, Sah and
Sawhney (arXiv:2402.17994v3) needed below. Use complexity P,
correlation threshold 1/P, and the same enlarged exponent for
the side threshold and all conclusions. The initial values remove
the zeroth-order part of the smoothness condition.

The statement is independent of number fields, polynomial coordinate
laws, and the auxiliary heights used for graph detection.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators commutatorElement Manifold ContDiff


namespace Frame

open AddCircle

variable {G I : Type} [Group G] [Fintype I] {ℓ : ℕ}

structure Correlation (B : Frame G I) (P L : ℕ) (g : Parameters ℓ → G)
    (F : G ⧸ B.Γ → ℂ) (m : ℤ) : Prop where
  polynomial : PolynomialPath B.layer g
  initial : g 0 = 1
  nonzero : m ≠ 0
  frequency : ∀ t u : ℝ, ‖m • ((t-u:ℝ) : AddCircle (1:ℝ))‖ ≤
    (P:ℝ) * B.quotient (B.line B.j t) (B.line B.j u)
  character : ∀ (t : ℝ) (x : G),
    F (B.line B.j t*x) = fourier m (t : AddCircle (1:ℝ)) * F x
  lip : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ P ∧
    (∀ x, ‖F x‖ ≤ a) ∧ ∀ x y, ‖F x - F y‖ ≤ b * B.quotient x y
  mean : (P:ℝ)⁻¹ ≤ ‖average L (fun x : G => F x) g‖

def Factored (B : Frame G I) (P L : ℕ) (g : Parameters ℓ → G) : Prop :=
  ∃ H : Subgroup G, H ⊓ B.axis = ⊥ ∧ B.height H P ∧
    ∃ ε γ, PolynomialPath B.layer ε ∧ PolynomialPath B.layer γ ∧
      ε 0 = 1 ∧ γ 0 = 1 ∧
      (∀ t, inBox L t → ∀ j,
        B.gauge.travel (ε t) (ε (t + Pi.single j 1)) ≤ (P:ℝ)/L) ∧
      (∃ q : ℕ, 0 < q ∧ q ≤ P ∧ ∀ t, (∀ j, 0 < t j) → ∀ i,
        ∃ n : ℤ, (q:ℝ) * B.second.symm (γ t) i = n) ∧
      ∀ t, (ε t)⁻¹ * g t * (γ t)⁻¹ ∈ H

end Frame

def exponent (c r : ℕ) := c*(r+1)^c

theorem exponent_tower (c : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => exponent c (u n)) :=
  (TowerBound.const c).mul ((hu.add (TowerBound.const 1)).variable_pow (TowerBound.const c))

def Estimate (ℓ s : ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ r P L, 0 < ℓ → 0 < s → 11 ≤ P → P^exponent c r ≤ L →
    ∀ {G I : Type} [Group G] [Fintype I] [TopologicalSpace G] [T2Space G]
      [ContractibleSpace G] [ChartedSpace (I → ℝ) G] [LieGroup 𝓘(ℝ, I → ℝ) ∞ G]
      (B : Frame G I), Fintype.card I ≤ r → B.Rational s P →
    ∀ (g : Parameters ℓ → G) F m, B.Correlation P L g F m → B.Factored (P^exponent c r) L g

end SarnakK.PrimeTransfer.MarkWave.Central
