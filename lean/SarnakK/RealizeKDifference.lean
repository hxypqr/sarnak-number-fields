module

public import SarnakK.RealizeKTable

/-!
# Degree saved by a filtered group difference

Subtract the multiplication law evaluated with its first argument
zero. Every surviving monomial uses at least one coordinate of the
first factor. This gives the full degree saving of that factor,
uniformly in the number of coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open Malcev PrimeTransfer PrimeTransfer.PowerPath Polynomial
open scoped Classical

variable {I : Type} {d k : ℕ}

theorem saving_sum {a : I →₀ ℕ} {f w : I → ℕ} {j : I} (hj : j ∈ a.support)
    (h : ∀ i, f i ≤ w i) (hj' : f j + k ≤ w j) :
    (∑ i ∈ a.support, a i * f i) + k ≤ Finsupp.weight w a := by
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ hj,← Finset.sum_erase_add _ (fun i => a i * w i) hj,
    add_assoc]
  refine Nat.add_le_add (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)) ?_
  have h₁ : k ≤ a j*k :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  exact (Nat.add_le_add_left h₁ _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hj')

theorem saving_degree {w : I → ℕ} (p : MvPolynomial (I ⊕ I) ℚ)
    (hp : p.weightedTotalDegree (Sum.elim w w) ≤ d)
    (z g : I → Polynomial ℝ) (hz : ∀ i, z i ≠ 0 → (z i).natDegree + k ≤ w i)
    (hg : ∀ i, (g i).natDegree ≤ w i) :
    (specialize (algebraMap ℚ ℝ) p (Sum.elim z g) -
      specialize (algebraMap ℚ ℝ) p (Sum.elim (fun _ => 0) g)).natDegree ≤ d-k := by
  let W := Sum.elim w w
  let F := Sum.elim z g
  let Z := Sum.elim (fun _ : I => (0 : Polynomial ℝ)) g
  have hle (i) : (F i).natDegree ≤ W i := by
    cases i with
    | inl j =>
      by_cases h : z j = 0
      · simp [F,h]
      exact (Nat.le_add_right _ k).trans (hz j h)
    | inr j => exact hg j
  unfold specialize
  rw [← Finset.sum_sub_distrib]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro a ha
  change (C _ * (∏ i ∈ a.support, F i ^ a i) -
    C _ * (∏ i ∈ a.support, Z i ^ a i)).natDegree ≤ _
  by_cases he : ∀ i ∈ a.support, F i = Z i
  · rw [Finset.prod_congr (s₂ := a.support) (g := fun i => Z i ^ a i) rfl
      (fun i hi => congrArg (· ^ a i) (he i hi)),sub_self,natDegree_zero]
    exact Nat.zero_le _
  push Not at he
  obtain ⟨u,hu,hne⟩ := he
  cases u with
  | inr j => exact (hne rfl).elim
  | inl j =>
    have hzero : Z (Sum.inl j) = 0 := rfl
    rw [Finset.prod_eq_zero (f := fun i => Z i ^ a i) hu (by
      rw [hzero,zero_pow (Finsupp.mem_support_iff.mp hu)]),mul_zero,sub_zero]
    have ht := (saving_sum (f := fun i => (F i).natDegree) hu hle (hz j hne)).trans
      ((MvPolynomial.le_weightedTotalDegree W ha).trans hp)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun _ _ => natDegree_pow_le).trans (by omega))

/-- An increment polynomial on all integers can be summed without
changing the initial value and with a degree loss of just one. -/
theorem integrate {u : ℤ → ℝ} {p : Polynomial ℝ} (hp : p.natDegree < d)
    (h : ∀ n : ℤ, u (n+1) - u n = p.eval (n:ℝ)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ n : ℤ, u n = q.eval (n:ℝ) := by
  obtain ⟨P,hP⟩ := ChainLaw.antidifference p
  let q := C (u 0) + P
  have h₀ : q.eval 0 = u 0 := by simpa [q] using congrArg (u 0 + ·) (hP 0)
  have hd (n : ℕ) : q.eval ((n:ℝ)+1) - q.eval (n:ℝ) = p.eval (n:ℝ) := by
    rw [← Nat.cast_succ]
    simp only [q,eval_add,eval_C,hP,Finset.sum_range_succ]
    ring
  have he : q.comp (X+1) - q = p := by
    apply on_naturals
    intro n
    simpa only [eval_sub,eval_comp,eval_add,eval_X,eval_one] using hd n
  have he' (n : ℤ) : u (n+1) - u n = q.eval ((n+1:ℤ):ℝ) - q.eval (n:ℝ) := by
    rw [h,← he,eval_sub,eval_comp,eval_add (p := X) (q := 1),eval_X,eval_one,Int.cast_add,Int.cast_one]
  refine ⟨q,difference_degree hp hd,?_⟩
  intro n
  induction n using Int.induction_on with
  | zero => simpa using h₀.symm
  | succ n ih =>
    have hh := he' (n:ℤ)
    rw [ih] at hh
    exact sub_left_injective hh
  | pred n ih =>
    have hh := he' (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at hh
    exact sub_right_injective hh

end SarnakK.Hecke.CoordinateInverse
