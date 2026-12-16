module

public import SarnakK.HeckeBridgeCongruence

/-!
# A factorial bound for rational values on a positive arithmetic grid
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

def node (q i : ℕ) : ℝ := ↑(q * (i+1))

def gridCost (D q d : ℕ) := D * (q*d.factorial)^d

theorem gridCost_pos (hD : 0 < D) (hq : 0 < q) : 0 < gridCost D q d :=
  Nat.mul_pos hD (pow_pos (Nat.mul_pos hq (Nat.factorial_pos _)) _)

theorem node_inj (hq : 0 < q) : Function.Injective (node q) := by
  intro a b h
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq (Nat.cast_injective (R := ℝ) h))

theorem node_inv (hq : 0 < q) (hi : i ≤ d) (hj : j ≤ d) (hne : i ≠ j) :
    ∃ z : ℤ, ((q*d.factorial:ℕ):ℝ) * (node q i - node q j)⁻¹ = z := by
  have hd : (i:ℤ)-j ∣ (d.factorial:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨z,hz⟩ := hd
  have he : (d.factorial:ℝ) = ((i:ℝ)-j)*z := by exact_mod_cast hz
  have h : node q i - node q j ≠ 0 := sub_ne_zero.mpr ((node_inj hq).ne hne)
  refine ⟨z,?_⟩
  rw [← div_eq_mul_inv,div_eq_iff h,Nat.cast_mul,he]
  unfold node
  push_cast
  ring

theorem node_cong (hq : 0 < q) (hi : i ≤ d) (hj : j ≤ d) (hne : i ≠ j)
    (hxy : Cong m 1 x y) :
    Cong m (q*d.factorial)
      ((Lagrange.basisDivisor (node q i) (node q j)).eval x)
      ((Lagrange.basisDivisor (node q i) (node q j)).eval y) := by
  obtain ⟨z,hz⟩ := node_inv hq hi hj hne
  have h0 : Cong m 1 (-node q j) (-node q j) := Cong.same (a := -((q*(j+1):ℕ):ℤ))
    (by simp [node])
  simp only [Lagrange.basisDivisor,eval_mul,eval_sub,eval_C,eval_X]
  simpa only [mul_one,sub_eq_add_neg] using (Cong.same hz).mul (hxy.add h0)

theorem basis_cong (hq : 0 < q) (hi : i ∈ Finset.range (d+1)) (hxy : Cong m 1 x y) :
    Cong m ((q*d.factorial)^d)
      ((Lagrange.basis (Finset.range (d+1)) (node q) i).eval x)
      ((Lagrange.basis (Finset.range (d+1)) (node q) i).eval y) := by
  let s := (Finset.range (d+1)).erase i
  have h : ∏ _ ∈ s, (q*d.factorial) = (q*d.factorial)^d := by
    rw [Finset.prod_const,show s.card = d by
      rw [show s = _ from rfl,Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]]
  rw [Lagrange.basis,eval_prod,eval_prod,← h]
  apply Cong.prod
  intro j hj
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
  exact node_cong hq (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj')) hji.symm hxy

theorem grid_cong {P : Polynomial ℝ} (hP : P.natDegree ≤ d) (hq : 0 < q)
    (h : ∀ i ≤ d, ∃ a : ℤ, (D:ℝ)*P.eval (node q i) = a) (hxy : Cong m 1 x y) :
    Cong m (gridCost D q d) (P.eval x) (P.eval y) := by
  have hd : P.degree < ↑(Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  rw [Lagrange.eq_interpolate (node_inj hq).injOn hd,Lagrange.interpolate_apply,
    eval_finsetSum,eval_finsetSum]
  apply Cong.sum
  intro i hi
  obtain ⟨a,ha⟩ := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [eval_mul,eval_mul,eval_C,eval_C]
  exact (Cong.same ha).mul (basis_cong hq hi hxy)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
