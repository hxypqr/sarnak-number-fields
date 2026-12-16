module

public import SarnakK.RaisingBridgeLaw

/-!
# First overlap moment from the row estimates

The two input row bounds are of different types. The sampled law uses
a second moment after summing over the other endpoint. The independent
auxiliary law needs only a first moment with one label fixed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Information
open scoped Classical

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (E : LiftExperiment ι κ ν)

theorem LiftExperiment.kernel_sum (f : ν → ℝ) :
    (∑ x, E.labelWeight x * (f (E.residue x) * E.kernel x)) =
      ∑ y, E.base y * f y := by
  have h := rowLoad_sum E.residue E.kernel (fun y => E.base y * f y)
  simp only [E.hk1,one_mul] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold LiftExperiment.labelWeight
  ring

theorem LiftExperiment.sample_overlap
    (hl : rowSecondMoment E.left (fun i => E.overlap i * E.pairs i)
      E.labelWeight E.labelLaw E.B) :
    ∑ i, E.overlap i * E.pairs i ≤ √E.B := by
  obtain ⟨Y,hY,hb,h⟩ := hl
  have hn (x : κ) (_ : x ∈ (Finset.univ : Finset κ)) : 0 ≤ E.labelWeight x * E.labelLaw x :=
    mul_nonneg (E.hm _) (mul_nonneg (E.hp _) (E.hk x))
  have he := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := rowLoad E.left (fun i => E.overlap i * E.pairs i)) hn
    (fun x _ => hY x) (fun x _ => h x)
  have hs := rowLoad_sum E.left (fun i => E.overlap i * E.pairs i) (fun _ => 1)
  simp only [mul_one] at hs
  have hm : ∑ x, E.labelWeight x * E.labelLaw x = 1 := (E.kernel_sum E.actual).trans E.h₁
  rw [hm,one_mul,← hs] at he
  have h' := Real.sqrt_le_sqrt (he.trans hb)
  rw [Real.sqrt_sq_eq_abs] at h'
  exact (le_abs_self _).trans h'

theorem LiftExperiment.aux_overlap
    (hl : ∀ x, rowLoad E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) x ≤
      E.C * E.labelWeight x) :
    ∑ i, E.overlap i * E.auxPairs i ≤ E.C := by
  have h := rowLoad_sum E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) E.auxLaw
  have hm : ∑ x, E.labelWeight x * E.auxLaw x = 1 := (E.kernel_sum E.uniform).trans E.h₂
  calc
    _ = ∑ x, rowLoad E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) x *
        E.auxLaw x := by
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold LiftExperiment.auxPairs productLabel
      ring
    _ ≤ ∑ x, E.C * (E.labelWeight x * E.auxLaw x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl x) (mul_nonneg (E.hu _).le (E.hk x))
    _ = _ := by rw [← Finset.mul_sum,hm,mul_one]

structure PairGeometry (E : LiftExperiment ι κ ν) : Prop where
  left : rowSecondMoment E.left (fun i => E.overlap i * E.pairs i)
    E.labelWeight E.labelLaw E.B
  right : rowSecondMoment E.right (fun i => E.overlap i * E.pairs i)
    E.labelWeight E.labelLaw E.B
  auxLeft : ∀ x, rowLoad E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) x ≤
    E.C * E.labelWeight x
  auxRight : ∀ x, rowLoad E.right (fun i => E.overlap i * E.weight i * E.auxLaw (E.left i)) x ≤
    E.C * E.labelWeight x

theorem PairGeometry.average {E : LiftExperiment ι κ ν} (h : PairGeometry E) :
    ∑ i, E.overlap i * (E.pairs i + E.auxPairs i) ≤ √E.B + E.C := by
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_le_add (E.sample_overlap h.left) (E.aux_overlap h.auxLeft)

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

theorem sampled_bounds (F : LabelData X R L) (o : X → O)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)
    (hI : ∑ j, F.w j * ∑ d, F.w d * pairKL F.p (F.label d) (F.label j) o ≤ I)
    (hM : √T.B + T.C ≤ T.M)
    (h : PairGeometry (sampledExperiment F o T I J hJ)) :
    PairBounds (sampledExperiment F o T I J hJ) := by
  refine ⟨sampled_ac F o T I J hJ, sampled_mass F o T I J hJ,
    h.left,h.right,h.auxLeft,h.auxRight,h.average.trans hM,?_⟩
  exact (sampled_information F o T I J hJ).trans_le hI

theorem select_experiment (F : LabelData X R L)
    (T : OverlapBounds (PairIndex X R L)) (c : D → ℝ)
    {C W θ : ℝ} (hC : 0 < C) (hd : ProductDensity F.p F.b F.u C)
    (hW : 0 ≤ W) (hw : ∀ d, F.w d ≤ W) (ht : 0 < θ)
    (hc : ∀ d, log (Fintype.card (R d × L d)) ≤ c d) (hM : √T.B + T.C ≤ T.M) :
    let Z := ∑ d, F.w d * c d
    ∃ G : Finset D, (∑ d ∈ G, c d) ≤ Z / θ ∧
      ∃ hJ : ∑ d, F.w d * residueKL F.p (F.b d) (revealLabels F.label G) (F.u d)
        ≤ W * (log C + Z / θ),
      let E := sampledExperiment F (revealLabels F.label G) T (θ * Z) (W * (log C + Z / θ)) hJ
      PairGeometry E → PairBounds E := by
  have hx : ∃ x, 0 < F.p x := by
    by_contra! h
    have hn := Finset.sum_nonpos (s := Finset.univ) fun x _ => h x
    linarith only [hn,F.pSum]
  obtain ⟨x,_⟩ := hx
  let _ : ∀ d, Nonempty (R d × L d) := fun d => ⟨F.label d x⟩
  obtain ⟨G,hg,hJ,_,hI⟩ := select_lift_labels F.p F.label F.b F.u F.w c
    (fun x => (F.hp x).le) F.pSum F.hu F.uSum hC hd hW F.hw hw hc ht
  exact ⟨G,hg,hJ,sampled_bounds F _ T _ _ hJ hI hM⟩

end SarnakK.PrimeTransfer
