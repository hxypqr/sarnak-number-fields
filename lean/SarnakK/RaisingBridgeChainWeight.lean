module

public import SarnakK.RaisingBridgeChain

/-!
# Exponential weights for a triangular group law

A polynomial correction which only uses earlier coordinates has
weighted degree at most the weight of the output. This allows the
original multiplication and inversion polynomials to be reused.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ChainLaw
open Malcev MvPolynomial
open scoped Classical

variable {ι : Type} {s d : ℕ}

theorem rational_ext {P Q : MvPolynomial ι ℚ}
    (h : ∀ x : ι → ℝ, P.eval₂ (algebraMap ℚ ℝ) x = Q.eval₂ (algebraMap ℚ ℝ) x) :
    P = Q := by
  apply MvPolynomial.funext
  intro x
  apply (algebraMap ℚ ℝ).injective
  rw [eval₂_comp,eval₂_comp,h]

theorem earlier_support (f : ι → ℕ) (P : MvPolynomial ι ℚ)
    (h : ∀ x y : ι → ℝ, (∀ i, f i < d → x i = y i) →
      P.eval₂ (algebraMap ℚ ℝ) x = P.eval₂ (algebraMap ℚ ℝ) y)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) :
    ∀ i ∈ m.support, f i < d := by
  let S := P.support.filter (fun a => ∀ i ∈ a.support, f i < d)
  have he : P = ∑ a ∈ S, monomial a (P.coeff a) := by
    apply rational_ext
    intro x
    let y (i : ι) := if f i < d then x i else 0
    rw [h x y (fun i hi => (ite_eq_left hi).symm)]
    change eval₂Hom _ _ P = eval₂Hom _ _ _
    conv_lhs => rw [P.as_sum,map_sum]
    rw [map_sum]
    calc
      _ = ∑ a ∈ S, eval₂Hom (algebraMap ℚ ℝ) y (monomial a (P.coeff a)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro a ha hn
        have hbad : ¬∀ i ∈ a.support, f i < d := fun h' => hn (Finset.mem_filter.mpr ⟨ha,h'⟩)
        push Not at hbad
        obtain ⟨i,hi,hine⟩ := hbad
        change eval₂ _ _ _ = _
        rw [eval₂_monomial,Finsupp.prod,Finset.prod_eq_zero hi, mul_zero]
        rw [show y i = 0 from ite_eq_right hine.not_gt,zero_pow (Finsupp.mem_support_iff.mp hi)]
      _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        change eval₂ _ _ _ = eval₂ _ _ _
        rw [eval₂_monomial,eval₂_monomial]
        exact congrArg _ (Finset.prod_congr rfl fun i hi =>
          congrArg (· ^ a i) (show y i = x i from ite_eq_left ((Finset.mem_filter.mp ha).2 i hi)))
  rw [he] at hm
  obtain ⟨a,ha,ham⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have hm' : m = a := Finset.mem_singleton.mp (support_monomial_subset ham)
  exact hm'.symm ▸ (Finset.mem_filter.mp ha).2

theorem weight_bound (f : ι → ℕ) (P : MvPolynomial ι ℚ) (hp : P.totalDegree ≤ s)
    (h : ∀ x y : ι → ℝ, (∀ i, f i < d → x i = y i) →
      P.eval₂ (algebraMap ℚ ℝ) x = P.eval₂ (algebraMap ℚ ℝ) y) :
    P.weightedTotalDegree (fun i => (s+1)^f i) ≤ (s+1)^d := by
  apply Finset.sup_le
  intro m hm
  have hlt := earlier_support f P h hm
  have hs : (∑ i ∈ m.support, m i) ≤ s := (le_totalDegree hm).trans hp
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ m.support, m i * (s+1)^d := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc,← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hlt _ hi))
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_comm ((s+1)^d)]
      exact Nat.mul_le_mul_right _ (hs.trans (Nat.le_succ _))

theorem weight_add {w : ι → ℕ} {P Q : MvPolynomial ι ℚ}
    (hp : P.weightedTotalDegree w ≤ d) (hq : Q.weightedTotalDegree w ≤ d) :
    (P+Q).weightedTotalDegree w ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (support_add hm) with h|h
  · exact (le_weightedTotalDegree _ h).trans hp
  exact (le_weightedTotalDegree _ h).trans hq

theorem weight_X (w : ι → ℕ) (i : ι) :
    (X i : MvPolynomial ι ℚ).weightedTotalDegree w = w i := by
  simp [weightedTotalDegree,support_X,Finsupp.weight_single]

def weights (r s : ℕ) (i : Fin r) := (s+1)^i.val

variable {G : Type} [Group G] {r : ℕ} {Y : G ≃ Space r} (h : ChainLaw Y)

include h in
theorem mul_weight (hs : 1 ≤ s) (i : Fin r)
    (P : MvPolynomial (Fin r ⊕ Fin r) ℚ) (hp : P.totalDegree ≤ s)
    (he : ∀ x y, Y (x*y) i = P.eval₂ (algebraMap ℚ ℝ) (Sum.elim (Y x) (Y y))) :
    P.weightedTotalDegree (Sum.elim (weights r s) (weights r s)) ≤ weights r s i := by
  let Q : MvPolynomial (Fin r ⊕ Fin r) ℚ := X (Sum.inl i) + X (Sum.inr i)
  let f := Sum.elim (fun u : Fin r => u.val) (fun u : Fin r => u.val)
  have hdeg : (P-Q).totalDegree ≤ s := (totalDegree_sub _ _).trans
    (max_le hp ((totalDegree_add _ _).trans (by simp [hs])))
  have hh : (P-Q).weightedTotalDegree (fun u => (s+1)^f u) ≤ (s+1)^i.val := by
    apply weight_bound f _ hdeg
    intro x y hu
    let left (z : Fin r ⊕ Fin r → ℝ) := Y.symm (fun l => z (.inl l))
    let right (z : Fin r ⊕ Fin r → ℝ) := Y.symm (fun l => z (.inr l))
    have ht (z : Fin r ⊕ Fin r → ℝ) :
        Sum.elim (Y (left z)) (Y (right z)) = z := by
      funext u
      cases u <;> simp [left,right]
    have hx := he (left x) (right x)
    have hy := he (left y) (right y)
    rw [ht] at hx hy
    have hl (l) (h' : l < i) : Y (left x) l = Y (left y) l := by
      simp only [left,Equiv.apply_symm_apply]; exact hu (.inl l) h'
    have hr (l) (h' : l < i) : Y (right x) l = Y (right y) l := by
      simp only [right,Equiv.apply_symm_apply]; exact hu (.inr l) h'
    have hab := h.product i hl hr
    rw [hx,hy] at hab
    simp only [left,right,Equiv.apply_symm_apply] at hab
    simp only [Q,eval₂_sub,eval₂_add,eval₂_X]
    linarith
  have hw : (fun u => (s+1)^f u) = Sum.elim (weights r s) (weights r s) := by
    funext u; cases u <;> rfl
  rw [hw] at hh
  rw [← sub_add_cancel P Q]
  exact weight_add hh (weight_add (weight_X _ _).le (weight_X _ _).le)

include h in
theorem inv_weight (hs : 1 ≤ s) (i : Fin r)
    (P : MvPolynomial (Fin r) ℚ) (hp : P.totalDegree ≤ s)
    (he : ∀ x, Y (x⁻¹) i = P.eval₂ (algebraMap ℚ ℝ) (Y x)) :
    P.weightedTotalDegree (weights r s) ≤ weights r s i := by
  have hdeg : (P + X i).totalDegree ≤ s := (totalDegree_add _ _).trans (max_le hp
    (by simpa using hs))
  have hh : (P+X i).weightedTotalDegree (weights r s) ≤ (s+1)^i.val := by
    apply weight_bound (fun u : Fin r => u.val) _ hdeg
    intro x y hu
    have he' := h.inverse (x := Y.symm x) (a := Y.symm y) i
      (fun j hj => by simpa using hu j hj)
    simp only [he,Equiv.apply_symm_apply] at he'
    rw [eval₂_add,eval₂_X,eval₂_add,eval₂_X]
    linarith
  have hx : (-X i : MvPolynomial (Fin r) ℚ).weightedTotalDegree (weights r s) ≤ weights r s i := by
    simp only [weightedTotalDegree,support_neg]
    exact (weight_X _ _).le
  rw [show P = P + X i + -X i by ring]
  exact weight_add hh hx

end SarnakK.PrimeTransfer.ChainLaw
