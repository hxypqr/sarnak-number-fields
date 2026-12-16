module

public import SarnakK.RaisingBridgeDual

/-!
# Moving overlap tests back to the original sampled blocks

Test a row marginal against an arbitrary function of its state and
label. Moving both the paired and unpaired tests to the state law
allows the other prime to be averaged before squaring the overlap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

abbrev ResidueOverlap (R : D → Type) := ∀ d j, R d → R j → ℝ

def overlapAt (K : ResidueOverlap R) (i : PairIndex X R L) :=
  K i.2.2.1 i.2.1 i.2.2.2.1.1 i.2.2.2.2.1

variable (F : LabelData X R L) (o : X → O) (K : ResidueOverlap R)

def LabelData.rowOverlap (K : ResidueOverlap R) (t : X) (d : D) :=
  ∑ j, F.w j * K d j (F.b d t) (F.b j t)

set_option maxHeartbeats 900000 in
theorem sampled_row_push (g : LabelIndex X R L → ℝ) :
    (∑ i, (overlapAt K i * F.joint o i) * g (labelLeft i)) =
    ∑ x, F.p x * ∑ d, F.w d * ∑ t, posterior F.p id o x t *
      (F.rowOverlap K t d * g (x,⟨d,F.label d t⟩)) := by
  have cell (x : X) (j d : D) :
      (∑ v : (R d × L d) × (R j × L j),
        (overlapAt K (x,⟨j,d,v⟩) * F.joint o (x,⟨j,d,v⟩)) * g (labelLeft (x,⟨j,d,v⟩))) =
      ∑ t, posterior F.p id o x t * (K d j (F.b d t) (F.b j t) *
        (F.p x * (F.w j * F.w d)) * g (x,⟨d,F.label d t⟩)) := by
    refine Eq.trans ?_ (posterior_on_state F.p (fun t => (F.label d t,F.label j t)) o x
      (fun v => K d j v.1.1 v.2.1 * (F.p x * (F.w j * F.w d)) * g (x,⟨d,v.1⟩)))
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [overlapAt,LabelData.joint,LabelData.pairWeight,labelLeft]
    ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, cell, LabelData.rowOverlap, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

theorem sampled_single_push (g : LabelIndex X R L → ℝ) :
    let E := sampledExperiment F o T I J hJ
    (∑ y, E.labelWeight y * E.labelLaw y * g y) =
    ∑ x, F.p x * ∑ d, F.w d * ∑ t, posterior F.p id o x t * g (x,⟨d,F.label d t⟩) := by
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, sampled_label_law, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  have h := posterior_on_state F.p (F.label d) o x (fun v => g (x,⟨d,v⟩))
  have h' := congrArg (F.p x * F.w d * ·) h
  simp only [Finset.mul_sum] at h'
  refine Eq.trans ?_ (Eq.trans h' ?_)
  · refine Finset.sum_congr rfl fun v _ => ?_
    change F.p x * F.w d * _ * _ = _
    rw [mul_assoc (F.p x * F.w d)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    ring

def LabelData.rowMoment (K : ResidueOverlap R) :=
  ∑ x, F.p x * ∑ d, F.w d * (F.rowOverlap K x d)^2

set_option maxHeartbeats 1100000 in
theorem sampled_left_second (hB : F.rowMoment K ≤ T.B)
    (hL : ∀ i, T.L i = overlapAt K i) :
    let E := sampledExperiment F o T I J hJ
    rowSecondMoment E.left (fun i => E.overlap i * E.pairs i) E.labelWeight E.labelLaw E.B := by
  let E := sampledExperiment F o T I J hJ
  have hn (x : X) := (F.hp x).le
  have hn' (x t : X) := (posterior_law F.p id o hn (F.hp x)).1 t
  refine rowSecondMoment_of_tests E.left (fun i => E.overlap i * E.pairs i)
    E.labelWeight E.labelLaw (fun y => mul_nonneg (E.hm _) (mul_nonneg (E.hp _) (E.hk y))) ?_
  intro g
  let Z (x : X) (d : D) (t : X) := g (x,⟨d,F.label d t⟩)
  have h₁ : (∑ i, E.overlap i * E.pairs i * g (E.left i)) =
      ∑ x, F.p x * ∑ d, F.w d * ∑ t, posterior F.p id o x t *
        (F.rowOverlap K t d * Z x d t) := by
    change (∑ i, T.L i * F.joint o i * g (labelLeft i)) = _
    simp only [hL]
    exact sampled_row_push F o K g
  have h₂ := sampled_single_push F o T I J hJ (fun y => (g y)^2)
  have h₃ : ∑ x, F.p x * ∑ d, F.w d * ∑ t, posterior F.p id o x t *
      (F.rowOverlap K t d)^2 ≤ T.B := by
    refine le_trans (le_of_eq ?_) hB
    unfold LabelData.rowMoment
    rw [← posterior_state_mean F.p o hn (fun t => ∑ d, F.w d * (F.rowOverlap K t d)^2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  refine le_trans ?_ (add_le_add h₃ (le_of_eq h₂.symm))
  rw [h₁,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hn x)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (F.hw d)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hn' x t)
  unfold Z
  linarith only [sq_nonneg (F.rowOverlap K t d - g (x,⟨d,F.label d t⟩))]

end SarnakK.PrimeTransfer
