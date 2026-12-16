module

public import SarnakK.HeckeBridgeKernel

/-!
# Dimension descent with a shared exceptional set for all outer factors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

variable {D V X : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]

namespace LiftProblem
variable {q : ∀ d, V → R d} {p a : LiftProblem q} {d : D} {r : R d} {ρ t u : ℝ}

/-- Pointwise substitution from a smaller problem. The substitution is
chosen for the individual test and row. No averaging estimate is required. -/
def PullsFrom (p a : LiftProblem q) (F : V → p.X → ℝ) (y : Slice q d r → p.X) : Prop :=
  ∃ w : V → a.X → p.X, (fun v x => F v (w v x)) ∈ a.tests ∧
    (∀ x ∈ a.orbit, (fun v => w v (x v)) ∈ p.orbit) ∧
    ∃ x ∈ a.rows d r, ∀ v, w v.val (x v) = y v

omit [Fintype D] [∀ d, Fintype (R d)] in
theorem PullsFrom.compare {F : V → p.X → ℝ} {y : Slice q d r → p.X}
    (h : PullsFrom p a F y) (ha : a.good u d r) :
    ∃ x ∈ p.orbit, (𝔼 v, F v.val (y v)) ≤ (𝔼 v, F v (x v)) + u := by
  obtain ⟨w,h₁,h₂,x,hx,he⟩ := h
  obtain ⟨b,hb,h⟩ := ha _ h₁ x hx
  exact ⟨_,h₂ b hb,by simpa only [he] using h⟩

/-- A finite list independent of the tests. The quotient is used for
small oscillations and the list for the remaining frequencies. -/
structure Reduction (p : LiftProblem q) (ρ t : ℝ) where
  quotient : LiftProblem q
  center : Central p quotient
  count : ℕ
  family : Fin count → LiftProblem q
  smaller : ∀ j, (family j).rank < p.rank
  u : ℝ
  ε : ℝ
  u_pos : 0 < u
  ε_pos : 0 < ε
  error : u + 3*ε ≤ t
  exceptional : ∀ d, R d → Prop
  budget : density ρ exceptional + (u + count*u) ≤ t
  factor : ∀ d r, ¬ exceptional d r →
    ∀ F ∈ p.tests, ∀ y ∈ p.rows d r, center.resonant ε F y →
      ∃ j, PullsFrom p (family j) F y

theorem Reduction.compare (z : Reduction p ρ t) (hρ : 0 ≤ ρ)
    (hq : z.quotient.comparison ρ z.u) (hf : ∀ j, (z.family j).comparison ρ z.u) :
    p.comparison ρ t := by
  obtain ⟨A,hA,ha⟩ := hq
  obtain ⟨B,hB,hb⟩ := simultaneous hρ hf
  rw [Fintype.card_fin] at hB
  refine ⟨fun d r => z.exceptional d r ∨ A d r ∨ B d r,?_,?_⟩
  · exact (density_or hρ z.exceptional (fun d r => A d r ∨ B d r)).trans
      ((add_le_add_right ((density_or hρ A B).trans (add_le_add hA hB)) _).trans z.budget)
  intro d r hr F hF y hy
  rcases z.center.alternative (d := d) (r := r) (u := z.u)
      (ha d r (fun h => hr (.inr (.inl h)))) z.ε_pos hF hy with h | h
  · obtain ⟨x,hx,he⟩ := h
    exact ⟨x,hx,he.trans (add_le_add_right z.error _)⟩
  obtain ⟨j,hj⟩ := z.factor d r (fun h => hr (.inl h)) F hF y hy h
  obtain ⟨x,hx,he⟩ := hj.compare (hb d r (fun h => hr (.inr (.inr h))) j)
  have hut : z.u ≤ t := le_trans (le_add_of_nonneg_right (by have := z.ε_pos; positivity)) z.error
  exact ⟨x,hx,he.trans (add_le_add_right hut _)⟩

theorem kernel_induction (hρ : 0 ≤ ρ) (C : LiftProblem q → ℝ → Prop)
    (hzero : ∀ p t, C p t → p.rank = 0 → p.comparison ρ t)
    (hstep : ∀ p t, C p t → 0 < p.rank → ∃ z : Reduction p ρ t,
      C z.quotient z.u ∧ ∀ j, C (z.family j) z.u)
    (h : C p t) : p.comparison ρ t := by
  induction p using WellFounded.induction (measure (fun p : LiftProblem q => p.rank)).wf
      generalizing t with
  | h p ih =>
    rcases Nat.eq_zero_or_pos p.rank with hz | hp
    · exact hzero p t h hz
    obtain ⟨z,hq,hf⟩ := hstep p t h hp
    exact z.compare hρ (ih _ z.center.smaller hq) (fun j => ih _ (z.smaller j) (hf j))

end LiftProblem
end SarnakK.PrimeTransfer.MarkWave
