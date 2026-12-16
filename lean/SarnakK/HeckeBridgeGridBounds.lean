module

public import SarnakK.HeckeBridgeDivisorBound

/-!
# A polynomial on a positive grid controls values and differences on a larger interval
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

variable {L : ℕ} {R B : ℝ} {P : Polynomial ℝ}

def atNode (d L i : ℕ) := Lagrange.basis (Finset.range (d+1)) (node (stride d L)) i

theorem atNode_bound (hi : i ∈ Finset.range (d+1)) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hx : |x| ≤ R * L) : |(atNode d L i).eval x| ≤ (amp d R)^d := by
  rw [atNode,Lagrange.basis,eval_prod]
  have h : ((Finset.range (d+1)).erase i).card = d := by
    rw [Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  refine (prod_bound (A := amp d R) ?_).trans_eq (by rw [h])
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
  exact divisor_bound h₁.symm (Nat.le_of_lt_succ (Finset.mem_range.mp h₂)) hl hr hx

theorem atNode_lip (hi : i ∈ Finset.range (d+1)) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hx : |x| ≤ R * L) (hy : |y| ≤ R * L) :
    |(atNode d L i).eval x - (atNode d L i).eval y| ≤ d * (amp d R)^d * (|x-y| / L) := by
  rw [atNode,Lagrange.basis,eval_prod,eval_prod]
  have h : ((Finset.range (d+1)).erase i).card = d := by
    rw [Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  refine (prod_difference (amp_nonneg (d := d) hr)
    (by positivity : 0 ≤ |x-y| / L) ?_ ?_ ?_).trans_eq (by rw [h])
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
    exact divisor_bound h₁.symm (Nat.le_of_lt_succ (Finset.mem_range.mp h₂)) hl hr hx
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
    exact divisor_bound h₁.symm (Nat.le_of_lt_succ (Finset.mem_range.mp h₂)) hl hr hy
  intro j hj
  exact divisor_lip (Finset.mem_erase.mp hj).1.symm hl hr

theorem grid_formula (hP : P.natDegree ≤ d) (hl : d+1 ≤ L) (x : ℝ) :
    P.eval x = ∑ i ∈ Finset.range (d+1),
      P.eval (node (stride d L) i) * (atNode d L i).eval x := by
  have hd : P.degree < ↑(Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  conv_lhs => rw [Lagrange.eq_interpolate (node_inj (stride_pos hl)).injOn hd,
    Lagrange.interpolate_apply,eval_finsetSum]
  simp only [eval_mul,eval_C,atNode]

def growth (d : ℕ) (R : ℝ) := ((d:ℝ)+1)*(amp d R)^d

theorem growth_nonneg (hr : 0 ≤ R) : 0 ≤ growth d R := by unfold growth amp; positivity

theorem grid_bound (hP : P.natDegree ≤ d) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (h : ∀ i ≤ d, |P.eval (node (stride d L) i)| ≤ B)
    (hx : |x| ≤ R * L) : |P.eval x| ≤ growth d R * B := by
  rw [grid_formula hP hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => B*(amp d R)^d) ?_).trans_eq ?_)
  · intro i hi
    rw [abs_mul]
    exact mul_le_mul (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (atNode_bound hi hl hr hx)
      (abs_nonneg _) ((abs_nonneg _).trans (h 0 (Nat.zero_le _)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,growth]
  push_cast
  ring

theorem grid_lip (hP : P.natDegree ≤ d) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (h : ∀ i ≤ d, |P.eval (node (stride d L) i)| ≤ B)
    (hx : |x| ≤ R * L) (hy : |y| ≤ R * L) :
    |P.eval x - P.eval y| ≤ d * growth d R * B * (|x-y| / L) := by
  rw [grid_formula hP hl x,grid_formula hP hl y,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => B*(d * (amp d R)^d * (|x-y| / L))) ?_).trans_eq ?_)
  · intro i hi
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (atNode_lip hi hl hr hx hy) (abs_nonneg _) ((abs_nonneg _).trans (h 0 (Nat.zero_le _)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,growth]
  push_cast
  ring

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
