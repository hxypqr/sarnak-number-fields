module

public import SarnakK.RowBridgeIdeals
public import SarnakK.RowBridgeJointFit

/-!
# Scalar conditions for the two finite concentration estimates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw
open scoped NumberField

variable {K T : Type} [Field K] [NumberField K] [Fintype T] [DecidableEq T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
    {V : Type} [Fintype V] (v : V → 𝓞 K)

/-- Each of the four comparisons uses one of these norm inequalities.
They apply to differences of the original sites, prior to division. -/
structure RowSeparation : Prop where
  suffix : ∀ (d : ∀ s, I s) (l : Σ s, I s), l ∉ rowKeep d → ∀ x y,
    Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm (rowModulus p d) * Ideal.absNorm (p l)
  mixed : ∀ (d : ∀ s, I s) (i : T) x y,
    Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm (rowModulus p d) * Ideal.absNorm (P i)
  reverse : ∀ (i : T) (l : Σ s, I s) x y,
    Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm (P i) * Ideal.absNorm (p l)
  top : ∀ i j : T, j ≠ i → ∀ x y,
    Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm (P i) * Ideal.absNorm (P j)

structure RowTilt where
  b : ℝ
  t : ℝ
  nonneg : 0 ≤ b
  pos : 0 < t
  small : t * (4 * b) ≤ 1/2

/-- The same cap on the suffix weights is used on each row. The
Bernstein parameter for the top primes is chosen independently. -/
structure RowScale (M : ℝ) (N : ℕ) where
  A : S → ℝ
  hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s
  L : ℝ
  θ : ℝ
  hL : 0 < L
  hθ : 0 ≤ θ
  clip : (∏ s, (1 + A s / Fintype.card (I s))) ≤ θ * L
  cells : RowTilt
  band : RowTilt
  suffix : ∀ d, M * Ideal.absNorm (rowModulus p d) / N *
    restBound (fun l => 𝓞 K ⧸ p l) A ≤ cells.b
  mixed : ∀ d i, M * Ideal.absNorm (rowModulus p d) / N *
    ((Fintype.card T : ℝ)⁻¹ * Ideal.absNorm (P i)) ≤ band.b
  reverse : ∀ i, M * Ideal.absNorm (P i) / N * L ≤ cells.b
  top : ∀ i j, M * Ideal.absNorm (P i) / N *
    ((Fintype.card T : ℝ)⁻¹ * Ideal.absNorm (P j)) ≤ band.b

variable {p P} {M : ℝ} {N : ℕ}

def RowScale.price (s : RowScale p P M N) (n H : ℕ) : ℝ :=
  comparisonCost
    (𝔼 d, suffixPenalty (fun l => 𝓞 K ⧸ p l) d n H s.cells.b s.cells.t)
    (primeBudget n s.band.b s.band.t 0 1)
    (clipPenalty (fun l => 𝓞 K ⧸ p l) n H s.cells.b s.cells.t s.θ)
    (primeBudget n s.band.b s.band.t (Fintype.card T : ℝ)⁻¹ 1)

end SarnakK.RecordFit
