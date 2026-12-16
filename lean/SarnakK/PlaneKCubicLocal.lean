module

public import SarnakK.PlaneKCubic
public import SarnakK.PlaneKCyclicLift

/-!
# Cyclic cubic witnesses and large localized third uniformity
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative
open Derivative.Lattice Derivative.Periodic
open scoped Classical BigOperators

def factor {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
    (χ : Fin r → AddChar G ℂ) (a : G) (L : V r →ₗ[ℝ] ℝ) (B : Form r)
    (T : Tri r) (ρ : ℝ) (x : G) :=
  Torus.phase (cubic 0 L B T (logs χ (x-a))) * tent ρ (logs χ (x-a))

def Local (C k N : ℕ) [NeZero N] (f : ℤ → ℝ) : Prop :=
  ∃ r ≤ (k+2)^C, ∃ χ : Fin r → AddChar (ZMod (2*N)) ℂ, ∃ a : ZMod (2*N), ∃ θ : AddChar (ZMod (2*N)) ℂ,
    ∃ (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r) (ρ : ℝ),
      (budget C k:ℝ)⁻¹ ≤ ρ ∧ ρ ≤ 1/4 ∧
      (budget C k:ℝ)⁻¹ ≤ ‖𝔼 x, cyclic N f x * θ x *
        Torus.phase (cubic 0 L B T (logs χ (x-a))) * tent ρ (logs χ (x-a))‖

def LargeU (C k N : ℕ) [NeZero N] (f : ℤ → ℝ) : Prop :=
  ∃ r ≤ (k+2)^C, ∃ χ : Fin r → AddChar (ZMod (2*N)) ℂ, ∃ a : ZMod (2*N),
    ∃ (L : V r →ₗ[ℝ] ℝ) (B : Form r) (T : Tri r) (ρ : ℝ),
      (budget C k:ℝ)⁻¹ ≤ ρ ∧ ρ ≤ 1/4 ∧
      (budget C k:ℝ)⁻¹ ≤ gowersPower 2 (fun x => cyclic N f x * factor χ a L B T ρ x)

end SarnakK.Hecke.CoordinateInverse.Cubic
