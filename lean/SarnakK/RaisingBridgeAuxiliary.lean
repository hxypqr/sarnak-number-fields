module

public import SarnakK.RaisingBridgeSymmetry

/-!
# Bounding the independent auxiliary rows

Fixing a label leaves a sum over the other prime and each of its
possible residues. The conditional row given that residue sums to one
even at residues unseen in the original state experiment.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

theorem rowLoad_labelLeft (f : PairIndex X R L → ℝ) (x : X) (d : D) (u : R d × L d) :
    rowLoad labelLeft f (x,⟨d,u⟩) = ∑ j, ∑ v, f (x,⟨j,d,(u,v)⟩) := by
  unfold rowLoad
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_sigma,Finset.sum_eq_single d]
    · rw [Fintype.sum_prod_type,Finset.sum_eq_single u]
      · simp [labelLeft]
      · intro t _ ht
        simp [labelLeft,ht]
      · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h =>
        hk (congrArg (fun v : LabelIndex X R L => v.2.1) h)
    · simp
  · intro t _ ht
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ht (congrArg Prod.fst h)
  · simp

variable (F : LabelData X R L) (o : X → O) (K : ResidueOverlap R)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

set_option maxHeartbeats 750000 in
theorem sampled_aux_left (hC : ∀ d j r, (∑ s, F.u j s * K d j r s) ≤ T.C)
    (hL : ∀ i, T.L i = overlapAt K i) :
    let E := sampledExperiment F o T I J hJ
    ∀ z, rowLoad E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) z ≤
      E.C * E.labelWeight z := by
  let E := sampledExperiment F o T I J hJ
  dsimp only
  rintro ⟨x,d,r,a⟩
  change rowLoad labelLeft (fun i => T.L i * F.pairWeight i * E.auxLaw (labelRight i))
    (x,⟨d,r,a⟩) ≤ T.C * (F.p x * F.w d)
  rw [rowLoad_labelLeft]
  have hu (j : D) (s : R j) :
      ∑ b, E.auxLaw (x,⟨j,s,b⟩) = F.u j s := by
    change ∑ b, F.u j s * conditionalRow F.p (F.b j) (F.a j) o
      (F.fallback j) x s b = F.u j s
    rw [← Finset.mul_sum,conditionalRow_sum,mul_one]
  calc
    _ = ∑ j, (∑ s, F.u j s * K d j r s) * (F.p x * (F.w j * F.w d)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hL,overlapAt,LabelData.pairWeight,labelRight,← Finset.mul_sum,hu]
      ring
    _ ≤ ∑ j, T.C * (F.p x * (F.w j * F.w d)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC d j r)
        (mul_nonneg (F.hp x).le (mul_nonneg (F.hw j) (F.hw d)))
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul,F.wSum,one_mul]

theorem sampled_geometry (hB : F.rowMoment K ≤ T.B)
    (hC : ∀ d j r, (∑ s, F.u j s * K d j r s) ≤ T.C)
    (hS : ∀ d j r s, K d j r s = K j d s r)
    (hL : ∀ i, T.L i = overlapAt K i) :
    PairGeometry (sampledExperiment F o T I J hJ) := by
  have hl := sampled_aux_left F o K T I J hJ hC hL
  refine ⟨sampled_left_second F o K T I J hJ hB hL,
    sampled_right_second F o K T I J hJ hB hS hL, hl, ?_⟩
  let E := sampledExperiment F o T I J hJ
  intro z
  change rowLoad labelRight (fun i => T.L i * F.pairWeight i * E.auxLaw (labelLeft i)) z ≤ _
  rw [rowLoad_flip]
  simp only [overlap_flip K T hS hL,F.weight_flip]
  exact hl z

end SarnakK.PrimeTransfer
