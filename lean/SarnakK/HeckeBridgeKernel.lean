module

public import SarnakK.HeckeBridgeLiftComparison
public import SarnakK.HeckeBridgeCircleShift
public import SarnakK.MarkWaveUnion

/-!
# The central quotient and simultaneous comparisons for lower-dimensional lifts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

variable {D V X : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]

open Vertical

/-- The base and residue classes stay fixed throughout the induction. -/
structure LiftProblem (q : ∀ d, V → R d) where
  X : Type
  tests : Set (V → X → ℝ)
  orbit : Set (V → X)
  rows : ∀ d r, Set (Slice q d r → X)
  rank : ℕ

namespace LiftProblem
variable {q : ∀ d, V → R d} {p a : LiftProblem q} {d : D} {r : R d} {ρ t u ε : ℝ}

abbrev comparison (p : LiftProblem q) (ρ t : ℝ) :=
  LiftComparison q p.tests p.orbit p.rows ρ t

def good (p : LiftProblem q) (u : ℝ) (d : D) (r : R d) : Prop :=
  ∀ F ∈ p.tests, ∀ y ∈ p.rows d r, ∃ x ∈ p.orbit,
    (𝔼 v : Slice q d r, F v.val (y v)) ≤ (𝔼 v, F v (x v)) + u

theorem simultaneous {I : Type} [Fintype I] (hρ : 0 ≤ ρ) {family : I → LiftProblem q}
    (h : ∀ i, (family i).comparison ρ u) :
    ∃ E : ∀ d, R d → Prop, density ρ E ≤ Fintype.card I * u ∧
      ∀ d r, ¬ E d r → ∀ i, (family i).good u d r := by
  unfold comparison LiftComparison at h
  choose E hE he using h
  refine ⟨fun d r => ∃ i, E i d r,(density_union hρ E).trans ?_,?_⟩
  · exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => u)
      (fun i _ => hE i)).trans_eq (by simp [nsmul_eq_mul])
  · exact fun d r hr i => he i d r (fun h => hr ⟨i,h⟩)

theorem density_or (hρ : 0 ≤ ρ) (A B : ∀ d, R d → Prop) :
    density ρ (fun d r => A d r ∨ B d r) ≤ density ρ A + density ρ B := by
  unfold density
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hρ
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases ha : A d r <;> by_cases hb : B d r <;> simp [ha,hb]

/-- A central circle in the kernel, and the problem on its quotient. -/
structure Central (p a : LiftProblem q) where
  shift : CircleShift p.X
  L : ℝ
  L_nonneg : 0 ≤ L
  continuous : ∀ F ∈ p.tests, ∀ v x, Continuous (fun z => F v (shift.act z x))
  variation : ∀ F ∈ p.tests, ∀ v x z,
    F v x - F v (shift.act z x) ≤ L * ‖fourier 1 z - 1‖
  quot : p.X → a.X
  test : ∀ F ∈ p.tests, ∃ G ∈ a.tests, ∀ v x, G v (quot x) = shift.average (F v) x
  local_proj : ∀ d r, ∀ y ∈ p.rows d r, (fun v => quot (y v)) ∈ a.rows d r
  lift : ∀ x ∈ a.orbit, ∃ y ∈ p.orbit, ∀ v, quot (y v) = x v
  translate : ∀ x ∈ p.orbit, ∀ z, (fun v => shift.act z (x v)) ∈ p.orbit
  smaller : a.rank < p.rank

def Central.resonant (c : Central p a) (ε : ℝ) (F : V → p.X → ℝ)
    (y : Slice q d r → p.X) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ |k| < (cutoff c.L ε:ℤ) ∧
    ε/(cutoff c.L ε:ℝ) < ‖𝔼 v, c.shift.project k (F v.val) (y v)‖

omit [Fintype D] [∀ d, Fintype (R d)] in
theorem Central.alternative (c : Central p a) (ha : a.good u d r) (hε : 0 < ε)
    {F : V → p.X → ℝ} (hF : F ∈ p.tests) {y : Slice q d r → p.X} (hy : y ∈ p.rows d r) :
    (∃ x ∈ p.orbit, (𝔼 v, F v.val (y v)) ≤ (𝔼 v, F v (x v)) + (u+3*ε)) ∨
      c.resonant ε F y := by
  by_cases h : (𝔼 v, c.shift.average (F v.val) (y v)) + 3*ε < (𝔼 v, F v.val (y v))
  · exact Or.inr (c.shift.detect (f := fun v : Slice q d r => F v.val) y
      (fun v => c.continuous F hF v.val (y v)) (fun v => c.variation F hF v.val (y v))
      c.L_nonneg hε h)
  obtain ⟨G,hG,hg⟩ := c.test F hF
  obtain ⟨x,hx,h₁⟩ := ha G hG _ (c.local_proj d r y hy)
  obtain ⟨w,hw,h₂⟩ := c.lift x hx
  obtain ⟨z,h₃⟩ := c.shift.choose_translate w (fun v => c.continuous F hF v (w v))
  refine Or.inl ⟨_,c.translate w hw z,?_⟩
  have h₄ : (𝔼 v, G v (x v)) = (𝔼 v, c.shift.average (F v) (w v)) := by
    simp only [← hg, h₂]
  simp only [hg,h₄] at h₁
  exact (le_of_not_gt h).trans ((add_le_add_left (h₁.trans (add_le_add_left h₃ _)) _).trans_eq
    (add_assoc _ _ _))

end LiftProblem
end SarnakK.PrimeTransfer.MarkWave
