module

public import SarnakK.PlaneKSanders
public import SarnakK.PlaneKSandersDoubles

/-!
# Quasipolynomial Bogolyubov lemma at fixed radius
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G} {k : ℕ}

theorem quasi_bogolyubov_fixed (hk : 1 ≤ k) (hA : (Fintype.card G:ℝ) ≤ 2^k*A.card) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ 2^40*k^5 ∧
      ∀ x ∈ bohr T (1/4), x ∈ A+A-(A+A) := by
  obtain ⟨S,hS,hs⟩ := quasi_bogolyubov hk hA
  obtain ⟨T,hT,ht⟩ := Sanders.fixed_tests S hk hS
  exact ⟨T,hT,fun x hx => hs x (ht hx)⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
