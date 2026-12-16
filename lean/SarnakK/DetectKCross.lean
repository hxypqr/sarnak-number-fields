module

public import SarnakK.RaisingBridgeFirstJet

/-!
# The mixed quadratic coefficient in a two-block polynomial law

Subtracting the two one-block specializations cancels every
second-order term of the input curves. The resulting coefficient
is bilinear in their velocities.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.PowerPath
open Polynomial
open scoped Classical BigOperators

variable {I : Type} [Fintype I]

theorem product_coeff_two (P Q : Polynomial ℝ) (hQ : Q.eval 0 = 0) :
    (P*Q).coeff 2 = P.eval 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 := by
  have ha : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul,ha]
  simp [coeff_zero_eq_eval_zero,hQ]

theorem mixed_step (f : ℚ →+* ℝ) (P : MvPolynomial (I ⊕ I) ℚ)
    (u v : I → Polynomial ℝ) (hu : ∀ i, (u i).eval 0 = 0) (hv : ∀ i, (v i).eval 0 = 0)
    (j : I ⊕ I) :
    (specialize f (P*MvPolynomial.X j) (Sum.elim u v)).coeff 2 =
      f (P.coeff 0) * (Sum.elim u v j).coeff 2 +
      ((∑ i, f (P.coeff (Finsupp.single (Sum.inl i) 1)) * (u i).coeff 1) +
        ∑ i, f (P.coeff (Finsupp.single (Sum.inr i) 1)) * (v i).coeff 1) *
          (Sum.elim u v j).coeff 1 := by
  let g := Sum.elim u v
  have hg (i : I ⊕ I) : (g i).eval 0 = 0 := by cases i <;> simp [g,hu,hv]
  have he : specialize f (P*MvPolynomial.X j) g = specialize f P g * g j := by
    apply on_naturals
    intro n
    rw [eval_specialize,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,eval_mul,eval_specialize]
  have h0 : (specialize f P g).eval 0 = f (P.coeff 0) := by
    rw [eval_specialize,← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero,
      MvPolynomial.eval₂_comp]
    congr 1
    funext i
    simp [hg]
  change (specialize f _ g).coeff 2 = _
  rw [he,product_coeff_two _ _ (hg j),h0,first_coeff _ _ _ hg,Fintype.sum_sum_type]
  rfl

theorem cross_coeff (P : MvPolynomial (I ⊕ I) ℚ) (u v : I → Polynomial ℝ)
    (hu : ∀ i, (u i).eval 0 = 0) (hv : ∀ i, (v i).eval 0 = 0) :
    (specialize (algebraMap ℚ ℝ) P (Sum.elim u v)).coeff 2 -
      (specialize (algebraMap ℚ ℝ) P (Sum.elim u (fun _ => 0))).coeff 2 -
      (specialize (algebraMap ℚ ℝ) P (Sum.elim (fun _ => 0) v)).coeff 2 =
      ∑ i, ∑ j, algebraMap ℚ ℝ (P.coeff
        (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1)) *
          (u i).coeff 1 * (v j).coeff 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have he (g : I ⊕ I → Polynomial ℝ) :
        specialize (algebraMap ℚ ℝ) (MvPolynomial.C a) g = C (algebraMap ℚ ℝ a) := by
      apply on_naturals
      intro n
      rw [eval_specialize,MvPolynomial.eval₂_C,eval_C]
    have hn (i j : I) : Finsupp.single (Sum.inl i : I ⊕ I) (1:ℕ) +
        Finsupp.single (Sum.inr j) 1 ≠ 0 := by
      intro h
      simpa using DFunLike.congr_fun h (Sum.inl i)
    simp [he,MvPolynomial.coeff_C,Ne.symm (hn _ _)]
  | add P Q hp hq =>
    have he (g : I ⊕ I → Polynomial ℝ) :
        specialize (algebraMap ℚ ℝ) (P+Q) g =
          specialize (algebraMap ℚ ℝ) P g + specialize (algebraMap ℚ ℝ) Q g := by
      apply on_naturals
      intro n
      rw [eval_specialize,MvPolynomial.eval₂_add,eval_add,eval_specialize,eval_specialize]
    simp only [he,coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    rw [← hp,← hq]
    ring
  | mul_X P k _ =>
    have hz (_ : I) : (0 : Polynomial ℝ).eval 0 = 0 := eval_zero
    rw [mixed_step _ _ _ _ hu hv,mixed_step _ _ _ _ hu hz,mixed_step _ _ _ _ hz hv]
    cases k with
    | inl k =>
      symm
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro i _ hik
        apply Finset.sum_eq_zero
        intro j _
        rw [MvPolynomial.coeff_mul_X']
        simp [Finsupp.mem_support_iff,hik.symm]
      · simp
      simp only [add_comm (Finsupp.single (Sum.inl k : I ⊕ I) (1:ℕ)),
        MvPolynomial.coeff_mul_X,Sum.elim_inl,coeff_zero,mul_zero,Finset.sum_const_zero,
        add_zero,zero_add,add_mul,Finset.sum_mul]
      simp only [mul_right_comm _ ((u k).coeff 1)]
      ring
    | inr k =>
      rw [Finset.sum_comm]
      symm
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro j _ hjk
        apply Finset.sum_eq_zero
        intro i _
        rw [MvPolynomial.coeff_mul_X']
        simp [Finsupp.mem_support_iff,hjk.symm]
      · simp
      simp only [MvPolynomial.coeff_mul_X,Sum.elim_inr,coeff_zero,mul_zero,Finset.sum_const_zero,
        add_zero,zero_add,add_mul,Finset.sum_mul]
      ring

end SarnakK.PrimeTransfer.PowerPath
