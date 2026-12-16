module

public import SarnakK.CornerProfit

/-!
# Uniform sizes of the finite tables and the induced loss
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

open Hecke

def CornerFamily (S : Set (G → ℂ)) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ m : ℕ → ℕ, TowerBound m ∧ ∀ n, ∀ g ∈ S, CornerTable g s (m n) (u n:ℝ)⁻¹

variable {u m : ℕ → ℕ}

theorem divisor_tower (d C : ℕ) (hu : TowerBound u) :
    TowerBound (fun n => stepDivisor d C (u n)) :=
  (TowerBound.const (64*C*10^d)).mul (hu.pow 2)

theorem loss_tower (s d C Q : ℕ) (hu : TowerBound u) (hm : TowerBound m) :
    TowerBound (fun n => probeLoss s d C Q (u n) (m n)) :=
  (((TowerBound.const (Q^d*C)).mul
    ((hm.pow (Fintype.card (BitFace s))).add (.const 1))).mul
    ((TowerBound.const 32).mul hu)).mul
    ((((TowerBound.const 2).mul (divisor_tower d C hu)).mul (.const Q)).pow d |>.pow s)

theorem probe_tower (s d C Q : ℕ) (hu : TowerBound u) (hm : TowerBound m) :
    RealTowerBound (fun n =>
      (((probeLoss s d C Q (u n) (m n):ℝ)⁻¹)^(2^s:ℕ))⁻¹) := by
  simpa only [inv_pow,inv_inv,Nat.cast_pow] using ((loss_tower s d C Q hu hm).pow (2^s)).real

end SarnakK.DifferenceLaw
