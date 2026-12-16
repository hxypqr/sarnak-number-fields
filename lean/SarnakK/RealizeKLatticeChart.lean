module

public import SarnakK.RealizeKLatticeProjection

/-!
# A lattice chart of a Bohr neighbourhood

The logarithm uses centered representatives. The evaluation map is
only required to be additive on the discrete subgroup.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G]

structure Chart (S : Finset (AddChar G ℂ)) (r : ℕ) where
  log : G → V r
  lattice : AddSubgroup (V r)
  finite : LocFinite lattice
  eval : V r → G
  mem : ∀ x, log x ∈ lattice
  proj : ∀ x, eval (log x) = x
  back : ∀ v ∈ lattice, ‖v‖ ≤ 1/4 → log (eval v) = v
  add : ∀ v ∈ lattice, ∀ w ∈ lattice, eval (v+w) = eval v + eval w
  half : ∀ x i, |log x i| ≤ 1/2
  carry : ∀ x y i, ∃ k : ℤ, log (x+y) i = log x i + log y i + (k:ℝ)
  small : ∀ v ∈ lattice, ‖v‖ ≤ 1/4 → eval v ∈ bohr S (8*‖v‖)
  narrow : ∃ T : Finset (AddChar G ℂ), T.card ≤ r ∧
    ∀ ρ : ℝ, 0 ≤ ρ → ∀ x ∈ bohr T ρ, ‖log x‖ ≤ ρ

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
