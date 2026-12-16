module

public import SarnakK.HeckeBridgeCircleNorm
public import SarnakK.HeckeBridgeDescent

/-!
# A circle extension and its quotient problem

A section need not preserve trajectories. Orbit and row sets on the
quotient are their projections, while the section is used only for
evaluating invariant tests.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.LiftProblem
open Vertical AddCircle
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
variable {D V : Type} [Fintype D] [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    {q : ∀ d, V → R d} {p : LiftProblem q}

structure Extension (p : LiftProblem q) where
  X : Type
  proj : p.X → X
  sectionMap : X → p.X
  shift : CircleShift p.X
  cover : ∀ y, ∃ z, shift.act z (sectionMap (proj y)) = y
  L : ℝ
  L_nonneg : 0 ≤ L
  motion : ∀ F ∈ p.tests, ∀ v x z, |F v x - F v (shift.act z x)| ≤ L * ‖z‖
  translate : ∀ x ∈ p.orbit, ∀ z, (fun v => shift.act z (x v)) ∈ p.orbit
  pos : 0 < p.rank

namespace Extension

variable (a : Extension p)

def down : LiftProblem q where
  X := a.X
  orbit := (fun x => a.proj ∘ x) '' p.orbit
  rows d r := (fun x => a.proj ∘ x) '' p.rows d r
  tests := (fun F v x => a.shift.average (F v) (a.sectionMap x)) '' p.tests
  rank := p.rank - 1

omit [Fintype D] [Fintype V] [∀ d, Fintype (R d)] in
theorem motion_continuous {F : V → p.X → ℝ} (h : F ∈ p.tests) (v : V) (x : p.X) :
    Continuous (fun z => F v (a.shift.act z x)) := by
  apply LipschitzWith.continuous (K := ⟨a.L,a.L_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro z t
  rw [Real.dist_eq,dist_eq_norm,norm_sub_rev]
  have he := a.motion F h v (a.shift.act z x) (t-z)
  rwa [← a.shift.add,sub_add_cancel] at he

def central : Central p a.down where
  shift := a.shift
  L := a.L
  L_nonneg := a.L_nonneg
  continuous _ h := a.motion_continuous h
  variation F h v x z :=
    (le_abs_self _).trans ((a.motion F h v x z).trans
      (mul_le_mul_of_nonneg_left (circle_norm_le z) a.L_nonneg))
  quot := a.proj
  test F h := by
    refine ⟨_,⟨F,h,rfl⟩,?_⟩
    intro v x
    obtain ⟨z,hz⟩ := a.cover x
    exact (a.shift.invariant (F v) z (a.sectionMap (a.proj x))).symm.trans
      (congrArg (a.shift.average (F v)) hz)
  local_proj _ _ y hy := ⟨y,hy,rfl⟩
  lift := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,fun _ => rfl⟩
  translate := a.translate
  smaller := Nat.sub_lt a.pos Nat.one_pos

end Extension
end SarnakK.PrimeTransfer.MarkWave.LiftProblem
