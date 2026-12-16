module

public import SarnakK.PlaneKHeisReduce
public import SarnakK.RealizeKShort

/-!
# The order-three inverse theorem reduces to local quadratic correlations

Only intervals beyond the interpolation range need a local Fourier
argument. The extra power in the budget absorbs the coordinate height,
the Lipschitz constant and the dimension of the explicit Heisenberg model.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev
open scoped Classical BigOperators

variable {r N D C : ℕ} {ρ : ℝ} {f : ℤ → ℝ}

theorem heisenberg_price (C z : ℕ) :
    budget C z + 100*(budget C z+1)^2 ≤ budget (C+12) z := by
  let D := budget C z
  have hd : 2 ≤ D := budget_two _ _
  have h₁ : D+1 ≤ D*2 := by omega
  have h₂ : 401 ≤ D^10 :=
    (le_trans (by decide : 401 ≤ 2^10) (Nat.pow_le_pow_left hd _))
  calc
    _ ≤ D^2+100*(D*2)^2 := Nat.add_le_add (Nat.le_self_pow (by decide) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
    _ = 401*D^2 := by ring
    _ ≤ D^10*D^2 := Nat.mul_le_mul_right _ h₂
    _ = D^12 := by ring
    _ ≤ _ := by
      unfold D budget
      rw [← pow_mul,pow_add (z+2) C]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (le_trans (by decide : 12 ≤ 2^12) (Nat.pow_le_pow_left (by omega) _)))

theorem LocalAt.filtered (h : LocalAt C) : FilteredAt 3 2 (C+12) := by
  apply filtered_of_long (by decide) (by decide) (fun z _ => budget_two _ z) (by omega)
  intro z hz N hN f hf hu
  have hD : 2 ≤ budget C z := budget_two _ _
  have hb := heisenberg_price C z
  have hN' := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : budget C z ≤ budget (C+12) z)) hN
  exact (h z hz N hN' f hf hu).filtered (by omega) hb

end SarnakK.Hecke.CoordinateInverse.Derivative
