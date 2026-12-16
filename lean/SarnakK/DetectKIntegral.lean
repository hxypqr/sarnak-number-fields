module

public import SarnakK.DetectKDescend

/-!
# The graph detection input reduces to central factorization on the integer lattice

This is a conditional reduction. The integral-coordinate estimate is
the remaining analytic input, including compatibility with the adapted
metric and filtration in the cited central factorization theorem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def IntegralCentralEstimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ D : ℕ → ℕ, (∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n))) ∧
    (∀ r, 0 < D r) ∧ ∀ r M L, 11 ≤ M → M^(D r) ≤ L →
    ∀ {X : PolynomialSpace e} (A : X.CentralData s M), X.ExactGrid → Fintype.card X.I ≤ r →
    ∀ g ψ m, CentralSignal A L g ψ m → factors A L (M^(D r)) g

def coverExponent (s r : ℕ) := 1 + clearExponent r s * 3 * (s+1)

def descendExponent (s : ℕ) (D : ℕ → ℕ) (r : ℕ) :=
  coverExponent s r * D r + clearExponent r s * 3

theorem descendExponent_tower {D : ℕ → ℕ}
    (hD : ∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => D (u n)))
    {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => descendExponent s D (u n)) := by
  have hc : TowerBound (fun n => clearExponent (u n) s * 3) :=
    ((TowerBound.const 1).add (hu.mul ((variable_power (TowerBound.const (s+1)) hu).add
      (variable_power (TowerBound.const (s+1)) (hu.add hu))))).mul (TowerBound.const 3)
  exact (((TowerBound.const 1).add (hc.mul (TowerBound.const (s+1)))).mul (hD u hu)).add hc

theorem IntegralCentralEstimate.central (h : IntegralCentralEstimate e s) : CentralEstimate e s := by
  obtain ⟨D,hD,hd,h⟩ := h
  refine ⟨descendExponent s D,fun _ hu => descendExponent_tower hD hu,
    fun r => Nat.add_pos_left (Nat.mul_pos (by unfold coverExponent; omega) (hd r)) _,?_⟩
  intro r M L hm hl X A hr g ψ m he
  obtain ⟨b,hb,hc⟩ := A.clear hr
  have hM : 0 < M := by omega
  let N := M^coverExponent s r
  have hn : 11 ≤ N := hm.trans (Nat.le_self_pow (by unfold coverExponent; omega) M)
  have ht := Nat.pow_le_pow_left hb 3
  have hy : dilationCost s M (b^3) ≤ N := by
    unfold N coverExponent
    rw [pow_add,pow_one,pow_mul,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
  have hq : (N^(D r)) * b^3 ≤ M^(descendExponent s D r) := by
    rw [descendExponent,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul_left _ ht
  have hL : N^(D r) ≤ L := (Nat.le_mul_of_pos_right _ hc.scale_pos).trans (hq.trans hl)
  exact hc.descend (h r N L hn hL (hc.lift A (by omega) hy)
    hc.exact_grid hr g ψ _ (hc.lift_signal _ _ he)) hq

theorem IntegralCentralEstimate.graphs (h : IntegralCentralEstimate e s) :
    Lifting.Bundle.Flag.GraphDetection e s :=
  h.central.lie.graphs

end SarnakK.PrimeTransfer.MarkWave
