module

public import SarnakK.RaisingBridgeNilFamily

/-!
# Quantitative bounds for monomials on a real coordinate box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial
open scoped Classical BigOperators

structure PairBound (R δ : ℝ) (d : ℕ) (x y : ℝ) : Prop where
  left : ‖x‖ ≤ R^d
  right : ‖y‖ ≤ R^d
  diff : ‖x-y‖ ≤ d*R^d*δ

namespace PairBound

variable {R δ x y u v : ℝ} {d n : ℕ}

theorem one (R δ : ℝ) : PairBound R δ 0 1 1 := by constructor <;> simp

theorem mul (h : PairBound R δ d x y) (g : PairBound R δ n u v) :
    PairBound R δ (d+n) (x*u) (y*v) := by
  constructor
  · rw [norm_mul,pow_add]
    exact mul_le_mul h.left g.left (norm_nonneg _) ((norm_nonneg _).trans h.left)
  · rw [norm_mul,pow_add]
    exact mul_le_mul h.right g.right (norm_nonneg _) ((norm_nonneg _).trans h.right)
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul h.left g.diff (norm_nonneg _) ((norm_nonneg _).trans h.left))
    (mul_le_mul h.diff g.right (norm_nonneg _) ((norm_nonneg _).trans h.diff))).trans_eq ?_
  rw [Nat.cast_add,pow_add]
  ring

theorem pow (h : PairBound R δ 1 x y) (k : ℕ) : PairBound R δ k (x^k) (y^k) := by
  induction k with
  | zero => simpa only [pow_zero] using one R δ
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem prod {I : Type} {x y : I → ℝ} {d : I → ℕ} (s : Finset I)
    (h : ∀ i, PairBound R δ (d i) (x i) (y i)) :
    PairBound R δ (∑ i ∈ s, d i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one R δ
  | @insert i s hi ih => simpa only [Finset.sum_insert hi,Finset.prod_insert hi] using (h i).mul ih

theorem raise (h : PairBound R δ d x y) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hd : d ≤ n) :
    PairBound R δ n x y := by
  have hp := pow_le_pow_right₀ hR hd
  exact ⟨h.left.trans hp,h.right.trans hp,h.diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hd) hp (pow_nonneg (zero_le_one.trans hR) _) (Nat.cast_nonneg _))
      hδ)⟩

theorem monomial {I : Type} [Fintype I] {x y : I → ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (a : I →₀ ℕ) :
    PairBound R ‖x-y‖ (∑ i ∈ a.support, a i) (∏ i ∈ a.support, x i ^ a i)
      (∏ i ∈ a.support, y i ^ a i) := by
  apply prod
  intro i
  apply PairBound.pow
  constructor
  · rw [pow_one]; exact (norm_le_pi_norm x i).trans hx
  · rw [pow_one]; exact (norm_le_pi_norm y i).trans hy
  rw [Nat.cast_one,pow_one,one_mul]
  exact (norm_le_pi_norm (x-y) i).trans (le_mul_of_one_le_left (norm_nonneg _) hR)

end PairBound

theorem polynomial_card {I : Type} [Fintype I] {p : MvPolynomial I ℚ}
    {s : ℕ} (hp : p.totalDegree ≤ s) : p.support.card ≤ (s+1)^Fintype.card I := by
  let f : ↥p.support → I → Fin (s+1) := fun a i =>
    ⟨a.val i,Nat.lt_succ_of_le ((monomial_le_degreeOf i a.property).trans
      ((degreeOf_le_totalDegree p i).trans hp))⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun he i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem rational_size {a : ℚ} {D : ℕ} (ha : a.num.natAbs ≤ D) :
    ‖algebraMap ℚ ℝ a‖ ≤ (D:ℝ) := by
  change ‖(a:ℝ)‖ ≤ (D:ℝ)
  rw [Rat.cast_def,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.den),← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast a.den_pos)).trans (Nat.cast_le.mpr ha)

end SarnakK.PrimeTransfer.MarkWave
