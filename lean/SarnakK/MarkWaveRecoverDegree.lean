module

public import SarnakK.MarkWaveGroup
public import SarnakK.HeckeBridgeOnRays

/-!
# Recovering weighted degree from preservation of polynomial paths

Dilate coordinate i by t to the power w i. The coefficient of degree
j on this line is precisely the j-th weighted homogeneous component.
Testing the line on integral times suffices for the converse to
graded polynomial substitution.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open MvPolynomial NumberField
open scoped Classical BigOperators

variable {I : Type} {w : I → ℕ} {p : MvPolynomial I ℚ} {d : ℕ}

def weightedRay (w : I → ℕ) (p : MvPolynomial I ℚ) (x : I → ℝ) : Polynomial ℝ :=
  ∑ a ∈ p.support, Polynomial.monomial (Finsupp.weight w a)
    ((algebraMap ℚ ℝ) (p.coeff a) * ∏ i ∈ a.support, x i ^ a i)

theorem weightedRay_eval (w : I → ℕ) (p : MvPolynomial I ℚ) (x : I → ℝ) (t : ℝ) :
    (weightedRay w p x).eval t = p.eval₂ (algebraMap ℚ ℝ) (fun i => x i * t^(w i)) := by
  rw [weightedRay,Polynomial.eval_finsetSum,eval₂_eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_monomial,mul_assoc,Finsupp.weight_apply]
  simp only [mul_pow,Finset.prod_mul_distrib,Finsupp.sum,smul_eq_mul,← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp only [Nat.mul_comm]

theorem weightedRay_coeff (w : I → ℕ) (p : MvPolynomial I ℚ) (x : I → ℝ) (j : ℕ) :
    (weightedRay w p x).coeff j =
      (weightedHomogeneousComponent w j p).eval₂ (algebraMap ℚ ℝ) x := by
  rw [weightedRay,Polynomial.finsetSum_coeff,eval₂_eq,support_weightedHomogeneousComponent,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_monomial,coeff_weightedHomogeneousComponent]
  split <;> simp_all

theorem recover_ray (h : ∀ x, (weightedRay w p x).natDegree ≤ d) :
    weightedTotalDegree w p ≤ d := by
  apply Finset.sup_le
  intro a ha
  by_contra! hd
  let j := Finsupp.weight w a
  have hz : weightedHomogeneousComponent w j p = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro x
    rw [map_zero,← eval₂_eq_eval_map,← weightedRay_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h x).trans_lt hd)
  have he := congrArg (fun q : MvPolynomial I ℚ => q.coeff a) hz
  apply mem_support_iff.mp ha
  simpa [coeff_weightedHomogeneousComponent,j] using he

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

theorem recover_degree
    (h : ∀ x : 𝓞 K → I → ℝ,
      (∀ i, (Terms.monomials e (w i)).Spans (fun v => x v i)) →
      (Terms.monomials e d).Spans (fun v => p.eval₂ (algebraMap ℚ ℝ) (x v))) :
    weightedTotalDegree w p ≤ d := by
  apply recover_ray
  intro x
  let i : Fin (Module.finrank ℚ K) := ⟨0,Module.finrank_pos⟩
  let a := e.symm (fun _ => (1:ℤ))
  have hi : (Terms.monomials e 1).Spans (fun v => (e v i:ℝ)) := by
    simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.constant,Terms.affineTerms,
      one_mul] using (Terms.monomials e 1).term_value ((),some i)
  let y (v : 𝓞 K) (j : I) := x j * (e v i:ℝ)^(w j)
  have hy (j) : (Terms.monomials e (w j)).Spans (fun v => y v j) := by
    simpa only [y,one_mul,mul_one] using (hi.nat_power (w j)).scalar (x j)
  obtain ⟨q,hq,he⟩ := (h y hy).rays 0 a
  have hq' : weightedRay w p x = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change (weightedRay w p x).eval (n:ℝ) = _
    rw [weightedRay_eval,← he]
    simp only [y,a,zero_add,map_nsmul,AddEquiv.apply_symm_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,mul_one,Int.cast_natCast]
  exact hq' ▸ hq

end SarnakK.Malcev
