module

public import SarnakK.RaisingBridgeRealPower

/-!
# A Lipschitz bound near zero from integer samples
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.PowerPath
open Polynomial Malcev
open scoped Classical

def unitPoly (p : Polynomial ℝ) : MvPolynomial Unit ℝ :=
  ∑ m ∈ Finset.range (p.natDegree+1), MvPolynomial.C (p.coeff m) * MvPolynomial.X () ^ m

theorem unitPoly_degree (p : Polynomial ℝ) :
    (unitPoly p).totalDegree ≤ p.natDegree := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (by
    rw [MvPolynomial.totalDegree_X,mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hm))

theorem unitPoly_eval (p : Polynomial ℝ) (t : ℝ) :
    MvPolynomial.eval (fun _ => t) (unitPoly p) = p.eval t := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [unitPoly,map_sum,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,
    eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]

theorem at_zero (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → |p.eval t - p.eval 0| ≤ C * |t| := by
  obtain ⟨C,hC,d,h⟩ := polynomial_modulus (unitPoly p)
  refine ⟨C,hC,?_⟩
  intro t ht
  have hh : ‖(fun _ : Unit => t)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => ht)
  have hs := (h le_rfl (fun _ => t) (fun _ => 0) hh (by simp)).2
  rw [unitPoly_eval,unitPoly_eval,Real.norm_eq_abs,one_pow,mul_one] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ hC)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  simp

theorem integer_modulus (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ s →
      ∀ B : ℝ, 0 ≤ B → (∀ n : ℕ, n ≤ s → |p.eval (n:ℝ)| ≤ B) →
      ∀ t : ℝ, |t| ≤ 1 → |p.eval t - p.eval 0| ≤ A * B * |t| := by
  let S := Finset.range (s+1)
  let q := Lagrange.basis S (fun n : ℕ => (n:ℝ))
  choose a ha he using fun n => at_zero (q n)
  have h₀ := Finset.sum_nonneg (s := S) fun n _ => ha n
  refine ⟨(∑ n ∈ S, a n)+1,by positivity,?_⟩
  intro p hp B hB hb t ht
  have hd : p.degree < S.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [show S.card = s+1 by simp [S]]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h (x : ℝ) : p.eval x = ∑ n ∈ S, p.eval (n:ℝ) * (q n).eval x := by
    have hp' := Lagrange.eq_interpolate (Nat.cast_injective (R := ℝ)).injOn hd
    rw [Lagrange.interpolate_apply] at hp'
    simpa only [q,eval_finsetSum,eval_mul,eval_C] using congrArg (eval x) hp'
  rw [h t,h 0,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, a n * B * |t| := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [← mul_sub,abs_mul,mul_comm (a n),mul_assoc]
      exact mul_le_mul (hb n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
        (he n t ht) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SarnakK.PrimeTransfer.PowerPath
