module

public import SarnakK.MarkWaveTopWeight
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Power polynomials in a weighted coordinate law

The coordinate difference at consecutive integral powers has lower
weight, since every surviving multiplication monomial contains a
variable from the right factor. Interpolation on natural numbers
upgrades this to a degree bound for the real power polynomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.PowerPath
open Polynomial
open scoped Classical

theorem on_naturals {p q : Polynomial ℝ} (h : ∀ n : ℕ, p.eval (n:ℝ) = q.eval (n:ℝ)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨n,rfl⟩
  exact h n

theorem difference_degree {p q : Polynomial ℝ} {d : ℕ}
    (hq : q.natDegree < d)
    (h : ∀ n : ℕ, p.eval ((n:ℝ)+1) - p.eval (n:ℝ) = q.eval (n:ℝ)) : p.natDegree ≤ d := by
  have he : p.comp (X+1) - p = q := by
    apply on_naturals
    intro n
    simpa only [eval_sub,eval_comp,eval_add,eval_X,eval_one] using h n
  have hd : fwdDiff (1:ℝ) p.eval = q.eval := by
    funext x
    rw [← he,eval_sub,eval_comp,eval_add,eval_X,eval_one]
    rfl
  by_contra! hlt
  have hp : p ≠ 0 := fun hz => by simp [hz] at hlt
  have hdeg : p.natDegree = (p.natDegree-1)+1 := by omega
  have hh : (fwdDiff (1:ℝ))^[p.natDegree] p.eval = 0 := by
    conv_lhs => rw [hdeg,Function.iterate_succ_apply,hd]
    exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at hh
  have hx := congrFun hh 0
  simp only [Pi.smul_apply,Pi.natCast_apply,Pi.zero_apply,smul_eq_mul] at hx
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hx

variable {ι : Type}

def specialize {R : Type} [CommSemiring R] (f : R →+* ℝ) (p : MvPolynomial ι R)
    (g : ι → Polynomial ℝ) : Polynomial ℝ :=
  ∑ a ∈ p.support, C (f (p.coeff a)) * ∏ i ∈ a.support, g i ^ a i

theorem eval_specialize {R : Type} [CommSemiring R] (f : R →+* ℝ) (p : MvPolynomial ι R)
    (g : ι → Polynomial ℝ) (t : ℝ) :
    (specialize f p g).eval t = p.eval₂ f (fun i => (g i).eval t) := by
  change evalRingHom t _ = _
  simp only [specialize,map_sum,map_mul,map_prod,map_pow,coe_evalRingHom,eval_C,
    MvPolynomial.eval₂_eq]

theorem mixed_degree {w : ι → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hd : 0 < d)
    (p : MvPolynomial (ι ⊕ ι) ℚ)
    (hp : p.weightedTotalDegree (Sum.elim w w) ≤ d)
    (g : ι → Polynomial ℝ) (hg : ∀ i, w i < d → (g i).natDegree ≤ w i)
    (x y : ι → ℝ) :
    (specialize (algebraMap ℚ ℝ) p (Sum.elim g (C ∘ x)) -
      specialize (algebraMap ℚ ℝ) p (Sum.elim g (C ∘ y))).natDegree < d := by
  let W := Sum.elim w w
  let F (z : ι → ℝ) := Sum.elim g (C ∘ z)
  have hW : ∀ i, 0 < W i := by rintro (i|i) <;> exact hw i
  unfold specialize
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d-1) ?_) (by omega)
  intro a ha
  have hweight : a.weight W ≤ d := (MvPolynomial.le_weightedTotalDegree W ha).trans hp
  by_cases he : ∀ i ∈ a.support, F x i = F y i
  · have ht : ∏ i ∈ a.support, F x i ^ a i = ∏ i ∈ a.support, F y i ^ a i :=
      Finset.prod_congr rfl fun i hi => congrArg (· ^ a i) (he i hi)
    change (C _ * (∏ i ∈ a.support, F x i ^ a i) -
      C _ * (∏ i ∈ a.support, F y i ^ a i)).natDegree ≤ _
    rw [ht,sub_self,natDegree_zero]; exact Nat.zero_le _
  push Not at he
  obtain ⟨u,hu,hne⟩ := he
  have hbound (z : ι → ℝ) :
      (C (algebraMap ℚ ℝ (p.coeff a)) * ∏ i ∈ a.support, F z i ^ a i).natDegree ≤ d-1 := by
    have hle (i) (hi : i ∈ a.support) : (F z i).natDegree ≤ W i := by
      cases i with
      | inl j =>
        exact hg j (lt_of_not_ge fun h => hne (by
          rw [Malcev.support_single hW hweight hi h u hu]; rfl))
      | inr j => simp [F]
    have hlt : (F z u).natDegree < W u := by
      cases u with
      | inl i => exact (hne rfl).elim
      | inr i => simpa [F,W] using hw i
    have hh : (∑ i ∈ a.support, a i * (F z i).natDegree) <
        ∑ i ∈ a.support, a i * W i :=
      Finset.sum_lt_sum (fun i hi => Nat.mul_le_mul_left _ (hle i hi))
        ⟨u,hu,Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu))⟩
    simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at hweight
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun _ _ => natDegree_pow_le).trans (by omega))
  exact (natDegree_sub_le _ _).trans (max_le (hbound x) (hbound y))

end SarnakK.PrimeTransfer.PowerPath
