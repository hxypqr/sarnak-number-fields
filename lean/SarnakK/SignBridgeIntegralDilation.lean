module

public import SarnakK.SignBridgeHorizontal

/-!
# Descent of an integral polynomial through coprime rational dilations

A monomial of degree j picks up the factor a^j. A second description after
a coprime dilation forces the corresponding integer divisibility coefficientwise.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open MvPolynomial

variable {ι : Type*}

def dilate (a : ℕ) (p : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ p.support, monomial m ((a:ℤ)^m.degree * p.coeff m)

theorem coeff_dilate (a : ℕ) (p : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (dilate a p).coeff m = (a:ℤ)^m.degree * p.coeff m := by
  simp only [dilate,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,mul_zero]

theorem eval_dilate (a : ℕ) (p : MvPolynomial ι ℤ) (x : ι → ℝ) :
    eval₂Hom (Int.castRingHom ℝ) x (dilate a p) =
      eval₂Hom (Int.castRingHom ℝ) ((a:ℝ) • x) p := by
  unfold dilate
  conv_rhs => rw [p.as_sum]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [eval₂Hom_monomial,eval₂Hom_monomial,map_mul,map_pow]
  simp only [Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_natCast]
  ring

theorem descend_dilation {a b : ℕ} (hab : Nat.Coprime a b) {p q : MvPolynomial ι ℤ}
    (he : dilate b p = dilate a q) :
    ∃ w : MvPolynomial ι ℤ, w.totalDegree ≤ p.totalDegree ∧ dilate a w = p := by
  let w := ∑ m ∈ p.support, monomial m (p.coeff m / (a:ℤ)^m.degree)
  have hw (m : ι →₀ ℕ) : w.coeff m = p.coeff m / (a:ℤ)^m.degree := by
    simp only [w,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h
      rw [notMem_support_iff.mp h,Int.zero_ediv]
  refine ⟨w,totalDegree_le_of_support_subset ?_,?_⟩
  · intro m hm
    by_contra h
    exact mem_support_iff.mp hm (by rw [hw,notMem_support_iff.mp h,Int.zero_ediv])
  apply MvPolynomial.ext
  intro m
  have hd := congrArg (fun z : MvPolynomial ι ℤ => z.coeff m) he
  simp only [coeff_dilate] at hd
  have hc : IsCoprime ((a:ℤ)^m.degree) ((b:ℤ)^m.degree) := hab.isCoprime.pow
  have hdv : (a:ℤ)^m.degree ∣ p.coeff m := hc.dvd_of_dvd_mul_left (by rw [hd]; exact dvd_mul_right _ _)
  rw [coeff_dilate,hw,mul_comm,Int.ediv_mul_cancel hdv]

end SarnakK.Horizontal
