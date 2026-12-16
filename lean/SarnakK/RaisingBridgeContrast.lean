module

public import SarnakK.RaisingBridgeSubset
public import SarnakK.RaisingBridgePush

/-!
# Mixed overlap moments from one-residue means

Freezing the residue of a distinguished prime turns an arbitrary
product of row overlaps into a product of single-coordinate tests.
The joint density bound is used once, irrespective of the degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

structure ResidueKernel {D : Type} {R : D → Type} [∀ i, Fintype (R i)]
    (u : ∀ i, R i → ℝ) where
  K : ResidueOverlap R
  A : ℝ
  C : ℝ
  hA : 0 ≤ A
  hC : 0 ≤ C
  nonneg : ∀ d j r s, 0 ≤ K d j r s
  bounded : ∀ d j r s, K d j r s ≤ A
  symmetric : ∀ d j r s, K d j r s = K j d s r
  diagonal : ∀ d r, K d d r r = 0
  mean : ∀ d j r, (∑ s, u j s * K d j r s) ≤ C

variable (F : LabelData X R L) (Q : ResidueKernel F.u) {H : ℝ}

def LabelData.cross (d j : D) (x : X) := Q.K d j (F.b d x) (F.b j x)

set_option maxHeartbeats 900000 in
omit [∀ d, Fintype (L d)] in
theorem LabelData.product_row (hd : ProductDensity F.p F.b F.u H)
    (d : D) (s : Finset D) (hs : d ∉ s) :
    (∑ x, F.p x * ∏ j ∈ s, F.cross Q d j x) ≤ H * Q.C ^ s.card := by
  have hn (j : D) (hj : j ∈ s) : j ≠ d := fun he => hs (he ▸ hj)
  have cell (r : R d) :
      (∑ x, F.p x * ((if F.b d x = r then 1 else 0) *
        ∏ j ∈ s, Q.K d j r (F.b j x))) ≤ H * (F.u d r * Q.C ^ s.card) := by
    let g : ∀ i, R i → ℝ := Function.update (fun i => Q.K d i r) d
      (fun y => if y = r then 1 else 0)
    let U : D → ℝ := Function.update (fun _ => Q.C) d (F.u d r)
    have hg (j : D) (y : R j) : 0 ≤ g j y := by
      by_cases hj : j = d
      · subst j
        simp only [g,Function.update_self]
        split <;> norm_num
      simpa only [g,Function.update_of_ne hj] using Q.nonneg d j r y
    have hU (j : D) : ∑ y, F.u j y * g j y ≤ U j := by
      by_cases hj : j = d
      · subst j
        simp [g,U,mul_ite]
      simpa only [g,U,Function.update_of_ne hj] using Q.mean d j r
    have h := hd.subset (fun x => (F.hp x).le) F.hu F.uSum (insert d s) g U hg hU
    have he (x : X) : (∏ j ∈ s, g j (F.b j x)) = ∏ j ∈ s, Q.K d j r (F.b j x) := by
      exact Finset.prod_congr rfl fun j hj => by simp only [g,Function.update_of_ne (hn j hj)]
    have he' : (∏ j ∈ s, U j) = Q.C ^ s.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by simp only [U,Function.update_of_ne (hn j hj)]
    simp only [Finset.prod_insert hs,he,he'] at h
    simpa only [g,U,Function.update_self] using h
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ => cell r
  rw [Finset.sum_comm,← Finset.mul_sum,← Finset.sum_mul,F.uSum,one_mul] at h
  simpa [LabelData.cross,ite_mul,mul_ite] using h

omit [∀ d, Fintype (L d)] in
theorem LabelData.mean_row (hH : 0 ≤ H) (hd : ProductDensity F.p F.b F.u H) (d j : D) :
    (∑ x, F.p x * F.cross Q d j x) ≤ H * Q.C := by
  by_cases h : d = j
  · subst j
    simpa only [LabelData.cross,Q.diagonal,mul_zero,Finset.sum_const_zero] using
      mul_nonneg hH Q.hC
  simpa using F.product_row Q hd d {j} (by simp [h])

omit [∀ d, Fintype (L d)] in
theorem LabelData.mixed_row (hH : 0 ≤ H) (hd : ProductDensity F.p F.b F.u H)
    (d j k : D) (h : j ≠ k) :
    (∑ x, F.p x * (F.cross Q d j x * F.cross Q d k x)) ≤ H * Q.C ^ 2 := by
  by_cases hj : d = j
  · subst j
    simpa only [LabelData.cross,Q.diagonal,zero_mul,mul_zero,Finset.sum_const_zero] using
      mul_nonneg hH (sq_nonneg Q.C)
  by_cases hk : d = k
  · subst k
    simpa only [LabelData.cross,Q.diagonal,mul_zero,Finset.sum_const_zero] using
      mul_nonneg hH (sq_nonneg Q.C)
  simpa [h] using F.product_row Q hd d {j,k} (by simp [hj,hk])

end SarnakK.PrimeTransfer
