module

public import SarnakK.RaisingBridgeContrast

/-!
# Unconditional second moment of the averaged overlap

After expanding the square, two distinct partners are charged at
the product of their means. A repeated partner is charged at the
maximum overlap times a single mean and costs the largest prime weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

variable (F : LabelData X R L) (Q : ResidueKernel F.u) {H W : ℝ}

omit [∀ d, Fintype (L d)] in
theorem LabelData.cross_average (hH : 0 ≤ H) (hd : ProductDensity F.p F.b F.u H) (d j k : D) :
    (∑ x, F.p x * (F.cross Q d j x * F.cross Q d k x)) ≤
    H * Q.C ^ 2 + if j = k then Q.A * (H * Q.C) else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hH (sq_nonneg _)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.mean_row Q hH hd d j) Q.hA)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm Q.A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Q.bounded _ _ _ _) (Q.nonneg _ _ _ _)) (F.hp x).le
  simpa [h] using F.mixed_row Q hH hd d j k h

omit [∀ d, Fintype (L d)] in
theorem LabelData.fixed_second (hH : 0 ≤ H) (hd : ProductDensity F.p F.b F.u H)
    (hw : ∀ i, F.w i ≤ W) (d : D) :
    (∑ x, F.p x * (F.rowOverlap Q.K x d)^2) ≤ H * Q.C ^ 2 + W * (Q.A * (H * Q.C)) := by
  let f (j k : D) := ∑ x, F.p x * (F.cross Q d j x * F.cross Q d k x)
  have he : (∑ x, F.p x * (F.rowOverlap Q.K x d)^2) =
      ∑ j, F.w j * ∑ k, F.w k * f j k := by
    simp only [LabelData.rowOverlap,sq,f,LabelData.cross,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hu (j : D) : (∑ k, F.w k * f j k) ≤ H * Q.C ^ 2 + W * (Q.A * (H * Q.C)) := by
    calc
      _ ≤ ∑ k, F.w k * (H * Q.C ^ 2 + if j = k then Q.A * (H * Q.C) else 0) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (F.cross_average Q hH hd d j k) (F.hw k)
      _ = H * Q.C ^ 2 + F.w j * (Q.A * (H * Q.C)) := by
        simp [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,F.wSum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw j)
        (mul_nonneg Q.hA (mul_nonneg hH Q.hC)))
  rw [he]
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (F.hw j)) ?_
  rw [← Finset.sum_mul,F.wSum,one_mul]

omit [∀ d, Fintype (L d)] in
theorem LabelData.second (hH : 0 ≤ H) (hd : ProductDensity F.p F.b F.u H)
    (hw : ∀ i, F.w i ≤ W) :
    F.rowMoment Q.K ≤ H * (Q.C ^ 2 + W * Q.A * Q.C) := by
  unfold LabelData.rowMoment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    mul_le_mul_of_nonneg_left (F.fixed_second Q hH hd hw d) (F.hw d)
  rw [← Finset.sum_mul,F.wSum,one_mul] at h
  refine le_trans ?_ (h.trans (le_of_eq (by ring)))
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun x _ =>
    le_of_eq (mul_left_comm _ _ _)

end SarnakK.PrimeTransfer
