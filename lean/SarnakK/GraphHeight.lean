module

public import SarnakK.GraphAutomorphism
public import SarnakK.MatrixHeight

/-!
# Numerator and denominator bounds for a graph isomorphism
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.GraphLie
open Finset LieModule LieAlgebra PrimeTransfer.MarkWave.Lifting
open scoped Classical BigOperators

open Matrix ColourMatrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ℕ}

def heightCost (n D : ℕ) := (n+1) * n.factorial * D^(n+1)

def HasHeight (M : Matrix ι ι ℚ) (H : ℕ) : Prop :=
  ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ H ∧ ∃ A : Matrix ι ι ℤ,
    (∀ i j, (A i j).natAbs ≤ H) ∧ (q:ℚ) • M = (Int.castRingHom ℚ).mapMatrix A

theorem graph_cramer (M : Matrix ι ι ℚ) (A B : Matrix ι ι ℤ)
    (h : M * (Int.castRingHom ℚ).mapMatrix B = (Int.castRingHom ℚ).mapMatrix A) :
    (B.det:ℚ) • M = (Int.castRingHom ℚ).mapMatrix (A * B.adjugate) := by
  rw [map_mul,← h,RingHom.map_adjugate,Matrix.mul_assoc,Matrix.mul_adjugate,
    Matrix.mul_smul,Matrix.mul_one,← RingHom.map_det]
  rfl

theorem graph_height (M : Matrix ι ι ℚ) (A B : Matrix ι ι ℤ)
    (h : M * (Int.castRingHom ℚ).mapMatrix B = (Int.castRingHom ℚ).mapMatrix A)
    (hb : B.det ≠ 0) (hd : 1 ≤ D)
    (ha : ∀ i j, (A i j).natAbs ≤ D) (hc : ∀ i j, (B i j).natAbs ≤ D) :
    HasHeight M (heightCost (Fintype.card ι) D) := by
  let n := Fintype.card ι
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hh (i j : ι) : |(B i j:ℝ)| ≤ D := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hc i j
  have h₁ (i j : ι) : (B.adjugate i j).natAbs ≤ n.factorial * D ^ n := by
    have ht := adjugate_entry_bound B hD hh i j
    rw [← Int.cast_abs,← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  refine ⟨B.det,hb,?_,A*B.adjugate,?_,graph_cramer M A B h⟩
  · have ht := det_bound B hD hh
    rw [← Int.cast_abs,← Int.natCast_natAbs] at ht
    have hl : B.det.natAbs ≤ n.factorial * D^n := by exact_mod_cast ht
    refine hl.trans ?_
    unfold heightCost
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (Nat.pow_le_pow_right hd (Nat.le_succ _))
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, (A i k * B.adjugate k j).natAbs := Int.natAbs_sum_le _ (fun k => A i k * B.adjugate k j)
    _ ≤ ∑ _ : ι, D * (n.factorial * D^n) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (ha i k) (h₁ k j)
    _ = n * n.factorial * D^(n+1) := by
      rw [sum_const,card_univ,smul_eq_mul,pow_succ]
      change n * _ = _
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end SarnakK.GraphLie
