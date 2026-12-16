module

public import SarnakK.RealizeKGraphVertical

/-!
# Polynomial cost of removing all nonzero vertical differences

Each cut reduces the number of bad characters by a constant factor.
A power of one plus that number pays for all successive cardinality
losses, with an exponent depending only on the Freiman order.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ} {V : Finset ℂ}

theorem cut_price {u v : ℕ} (hv : 0 < v) (hu : 3*u ≤ 2*v) (L : ℕ) :
    L * (u+1)^(6*L) ≤ (v+1)^(6*L) := by
  have h : 6*(u+1) ≤ 5*(v+1) := by omega
  have hp : 5^(6*L)*L ≤ 6^(6*L) := by
    rw [pow_mul,pow_mul]
    refine (Nat.mul_le_mul_left ((5^6)^L) (Nat.lt_two_pow_self.le)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5^(6*L))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left h _

theorem remove_vertical (ψ : G → AddChar G ℂ) (hm : 0 < m)
    (hv : CircleCover m V) (A : Finset G) :
    ∃ B ⊆ A, A.card ≤ ((vertical ψ m A).card+1)^(6*V.card) * B.card ∧
      vertical ψ m B = ∅ := by
  by_cases he : vertical ψ m A = ∅
  · exact ⟨A,Finset.Subset.refl _,by simp [he],he⟩
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  obtain ⟨B,hs,hb,hc⟩ := decrease_vertical ψ hm hv A
  obtain ⟨C,hsub,hc',he'⟩ := remove_vertical ψ hm hv B
  refine ⟨C,hsub.trans hs,hb.trans ((Nat.mul_le_mul_left _ hc').trans ?_),he'⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (cut_price hn hc V.card)
termination_by (vertical ψ m A).card
decreasing_by omega

end SarnakK.Hecke.CoordinateInverse.Derivative
