module

public import SarnakK.DetectKChange

/-! # Bracket-polynomial alternative with explicit dimension dependence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


def bracketCost (r : ℕ) := driftCost (r+1)*3*driftCost r

theorem bracketCost_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => bracketCost (u n)) := by
  have h {v : ℕ → ℕ} (hv : TowerBound v) : TowerBound (fun n => driftCost (v n)) :=
    ((TowerBound.const 10).mul ((TowerBound.const 8).add
      ((TowerBound.const 8).mul hv))).add (TowerBound.const 1)
  exact ((h (hu.add (TowerBound.const 1))).mul (TowerBound.const 3)).mul (h hu)

theorem Bracket.alternative (hm : 11 ≤ M) (hi : Fintype.card I+1 ≤ M) (hr : Fintype.card I ≤ r)
    (hl : M^bracketCost r ≤ L) (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ M) (h : Bracket L M A α β ζ x) :
    Relation L (M^bracketCost r) γ ∨ Simultaneous L (M^bracketCost r) ζ := by
  let H := M^driftCost (r+1)
  have hM : M ≤ H := Nat.le_self_pow (by unfold driftCost; omega) _
  have hp : 0 < H := by omega
  have ht : H < H^3 := by
    simpa only [pow_one] using pow_lt_pow_right₀ (show 1 < H by omega) (by omega : 1 < 3)
  have h₁ := ht.trans_le (show H^3 ≤ (H^3)^driftCost r from Nat.le_self_pow
    (by unfold driftCost; omega) _)
  rw [bracketCost,pow_mul,pow_mul] at hl ⊢
  rcases h.mixed hm hi hr (h₁.trans_le hl) ha hd hx hz with h'|⟨q,k,hq,hq',hk,hh⟩
  · exact Or.inl (h'.mono h₁.le)
  rw [← Nat.cast_pow] at hh
  exact h.remove hm (by omega) hr hM hl ha hd hx hz hq hq' hk hh

end SarnakK.PrimeTransfer.MarkWave.OneParameter
