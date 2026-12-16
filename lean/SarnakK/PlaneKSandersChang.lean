module

public import SarnakK.PlaneKSandersStage

/-!
# Chang covering at threshold one half

A set of density at least 2⁻ᵏ has all its large characters controlled
by at most 128 k tests. No assumptions on the exponent of the group
are needed.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

theorem chang [Nonempty T] (hk : (Fintype.card G:ℝ) ≤ 2^k*T.card) {ρ : ℝ}
    (hr : 0 ≤ ρ) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 128*k ∧
      ∀ χ, 1/2 ≤ ‖moment T χ‖ → Controlled S ρ (128*k) χ := by
  by_contra! h
  have grow (n : ℕ) : ∃ S R V, Stage T ρ n S R V := by
    induction n with
    | zero => exact ⟨_,_,_,initial T ρ⟩
    | succ n ih =>
      obtain ⟨S,R,V,hs⟩ := ih
      have hn := hs.bound hk
      obtain ⟨χ,hχ,hc⟩ := h S (hs.size.trans hn)
      refine ⟨_,_,_,hs.step hr χ hχ (fun h' => hc ?_)⟩
      exact fun x hx => (h' x hx).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hn) hr)
  obtain ⟨S,R,V,hs⟩ := grow (128*k+1)
  exact (Nat.not_succ_le_self _) (hs.bound hk)

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
