module

public import SarnakK.RaisingBridgePush

/-!
# Reversing the two labels

The sampled pair law is invariant under exchanging its endpoints.
Only the symmetric residue overlap is needed to transfer an estimate
on the first endpoint to the second endpoint.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

def pairFlip (i : PairIndex X R L) : PairIndex X R L :=
  (i.1,⟨i.2.2.1,i.2.1,(i.2.2.2.2,i.2.2.2.1)⟩)

def pairFlipEquiv : Equiv.Perm (PairIndex X R L) :=
  ⟨pairFlip,pairFlip,fun _ => rfl,fun _ => rfl⟩

theorem rowLoad_flip (f : PairIndex X R L → ℝ) (z : LabelIndex X R L) :
    rowLoad labelRight f z = rowLoad labelLeft (fun i => f (pairFlip i)) z := by
  rw [rowLoad,rowLoad,← Equiv.sum_comp pairFlipEquiv]
  rfl

variable (F : LabelData X R L) (o : X → O) (K : ResidueOverlap R)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

omit [∀ d, Fintype (L d)] in
theorem LabelData.weight_flip (i : PairIndex X R L) :
    F.pairWeight (pairFlip i) = F.pairWeight i := by
  simp only [LabelData.pairWeight,pairFlip,mul_comm (F.w i.2.2.1) (F.w i.2.1)]

omit [∀ d, Fintype (L d)] in
theorem LabelData.joint_flip (i : PairIndex X R L) :
    F.joint o (pairFlip i) = F.joint o i := by
  unfold LabelData.joint
  rw [F.weight_flip]
  obtain ⟨x,j,d,u,v⟩ := i
  simp only [pairFlip,posterior,Prod.mk.injEq,and_comm]

omit [Fintype X] [Fintype D] [∀ d, Fintype (R d)] [∀ d, Fintype (L d)] in
theorem overlap_flip (hS : ∀ d j r s, K d j r s = K j d s r)
    (hL : ∀ i, T.L i = overlapAt K i) (i : PairIndex X R L) :
    T.L (pairFlip i) = T.L i := by
  rw [hL,hL]
  exact hS _ _ _ _

theorem sampled_right_second (hB : F.rowMoment K ≤ T.B)
    (hS : ∀ d j r s, K d j r s = K j d s r) (hL : ∀ i, T.L i = overlapAt K i) :
    let E := sampledExperiment F o T I J hJ
    rowSecondMoment E.right (fun i => E.overlap i * E.pairs i) E.labelWeight E.labelLaw E.B := by
  obtain ⟨Y,hY,hY',h⟩ := sampled_left_second F o K T I J hJ hB hL
  refine ⟨Y,hY,hY',fun z => ?_⟩
  change rowLoad labelRight (fun i => T.L i * F.joint o i) z ^ 2 ≤ _
  rw [rowLoad_flip]
  simp only [overlap_flip K T hS hL,F.joint_flip]
  exact h z

end SarnakK.PrimeTransfer
