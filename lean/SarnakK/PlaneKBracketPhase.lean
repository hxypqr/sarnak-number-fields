module

public import SarnakK.PlaneKBracketSep

/-!
# Simultaneous phases and their real lifts
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

abbrev V (d : ℕ) := Fin d → ℝ
abbrev Target (d : ℕ) := Fin d → U

def phase : ℝ →+ U where
  toFun t := Additive.ofMul (Circle.exp (2*Real.pi*t))
  map_zero' := by apply val_injective; change Torus.phase 0 = 1; simp [Torus.phase]
  map_add' x y := val_injective (Torus.phase_add x y)

theorem phase_val (t : ℝ) : val (phase t) = Torus.phase t := rfl

theorem phase_eq {x y : ℝ} (h : phase x = phase y) : ∃ z : ℤ, x = y + z :=
  Lattice.phase_equal (congrArg val h)

theorem phase_int (z : ℤ) : phase z = 0 := by
  apply val_injective
  rw [phase_val,val_zero,show Torus.phase z = Torus.phase 0 by
    simpa only [zero_add] using Torus.phase_periodic 0 z]
  simp [Torus.phase]

theorem phase_onto : Function.Surjective phase := by
  intro z
  obtain ⟨x,hx⟩ := phase_surjective (val_norm z)
  exact ⟨x,val_injective hx⟩

def phases (d : ℕ) : V d →+ Target d where
  toFun x j := phase (x j)
  map_zero' := funext fun _ => map_zero phase
  map_add' x y := funext fun j => map_add phase (x j) (y j)

theorem phases_apply (x : V d) (j : Fin d) : phases d x j = phase (x j) := rfl

theorem phases_onto (d : ℕ) : Function.Surjective (phases d) := by
  intro y
  choose x hx using fun j => phase_onto (y j)
  exact ⟨x,funext hx⟩

def bracket (t : ℝ) := t - round t

theorem bracket_abs (t : ℝ) : |bracket t| ≤ 1/2 := abs_sub_round _

theorem bracket_phase (t : ℝ) : phase (bracket t) = phase t := by
  rw [bracket,map_sub,phase_int,sub_zero]

def coordinates (M : ℕ) (l : Fin k → ℤ) (h : ℤ) : V k :=
  fun i => bracket (l i*(h:ℝ)/M)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
