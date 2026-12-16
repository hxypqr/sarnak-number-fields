module

public import SarnakK.MarkWaveDensity

/-!
# One-sided comparison of all local and global lifts over a fixed base
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

variable {D V X : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]

/-- All tests and local lifts are chosen after the exceptional set. -/
def LiftComparison (q : ∀ d, V → R d) (tests : Set (V → X → ℝ))
    (orbit : Set (V → X)) (rows : ∀ d r, Set (Slice q d r → X)) (ρ t : ℝ) : Prop :=
  ∃ E : ∀ d, R d → Prop, density ρ E ≤ t ∧
    ∀ d r, ¬ E d r → ∀ F ∈ tests, ∀ y ∈ rows d r, ∃ x ∈ orbit,
      (𝔼 v : Slice q d r, F v.val (y v)) ≤ (𝔼 v : V, F v (x v)) + t

variable {q : ∀ d, V → R d} {ρ t u : ℝ} {tests : Set (V → X → ℝ)}
    {orbit : Set (V → X)} {rows : ∀ d r, Set (Slice q d r → X)}

theorem LiftComparison.weaken (h : LiftComparison q tests orbit rows ρ t) (htu : t ≤ u) :
    LiftComparison q tests orbit rows ρ u := by
  obtain ⟨E,hE,h⟩ := h
  refine ⟨E,hE.trans htu,?_⟩
  intro d r hr F hF y hy
  obtain ⟨x,hx,he⟩ := h d r hr F hF y hy
  exact ⟨x,hx,he.trans (add_le_add_right htu _)⟩

theorem LiftComparison.restrict (h : LiftComparison q tests orbit rows ρ t)
    {tests' : Set (V → X → ℝ)} {orbit' : Set (V → X)} {rows' : ∀ d r, Set (Slice q d r → X)}
    (h₁ : tests' ⊆ tests) (h₂ : orbit ⊆ orbit') (h₃ : ∀ d r, rows' d r ⊆ rows d r) :
    LiftComparison q tests' orbit' rows' ρ t := by
  obtain ⟨E,hE,h⟩ := h
  refine ⟨E,hE,?_⟩
  intro d r hr F hF y hy
  obtain ⟨x,hx,he⟩ := h d r hr F (h₁ hF) y (h₃ d r hy)
  exact ⟨x,h₂ hx,he⟩

end SarnakK.PrimeTransfer.MarkWave
