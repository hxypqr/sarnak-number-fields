module

public import SarnakK.RaisingBridgeSelectSample

/-!
# Reading the two experiments as averages on the block starts

Testing a label with a word determined by the observation is exactly
testing the original sampled state. For a pair of labels the auxiliary
law factors, with the same state in its two conditional marginals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X O D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

variable (F : LabelData X R L) (o : X → O)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

def LabelData.auxiliary (x : X) (d : D) (u : R d × L d) :=
  F.u d u.1 * conditionalRow F.p (F.b d) (F.a d) o (F.fallback d) x u.1 u.2

theorem sampled_actual (g : LabelIndex X R L → ℝ)
    (hg : ∀ x y, o x = o y → ∀ d u, g (x,⟨d,u⟩) = g (y,⟨d,u⟩)) :
    (sampledExperiment F o T I J hJ).actualMean g =
      ∑ x, F.p x * ∑ d, F.w d * g (x,⟨d,F.label d x⟩) := by
  unfold LiftExperiment.actualMean
  rw [sampled_single_push]
  have ht := posterior_transfer F.p id o (fun x => (F.hp x).le)
    (fun x t => ∑ d, F.w d * g (x,⟨d,F.label d t⟩))
    (fun x y h => funext fun t => Finset.sum_congr rfl fun d _ => by rw [hg x y h])
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem sampled_aux (g : LabelIndex X R L → ℝ) :
    (sampledExperiment F o T I J hJ).auxMean g =
      ∑ x, F.p x * ∑ d, F.w d * ∑ u, F.auxiliary o x d u * g (x,⟨d,u⟩) := by
  unfold LiftExperiment.auxMean
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun u _ => ?_
  change F.p x * F.w d * F.auxiliary o x d u * _ = _
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
theorem sampled_pair_actual (f : ∀ d j, R d × L d → R j × L j → ℝ) :
    let g := fun i : PairIndex X R L => f i.2.2.1 i.2.1 i.2.2.2.1 i.2.2.2.2
    (∑ i, F.joint o i * g i) =
      ∑ x, F.p x * ∑ j, F.w j * ∑ d, F.w d * f d j (F.label d x) (F.label j x) := by
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,LabelData.joint,LabelData.pairWeight,Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x j =>
    ∑ d, F.p x * (F.w j * (F.w d * f d j (F.label d x) (F.label j x))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun x d =>
    F.p x * (F.w j * (F.w d * f d j (F.label d x) (F.label j x))))]
  refine Finset.sum_congr rfl fun d _ => ?_
  have ht := posterior_transfer F.p (fun t => (F.label d t,F.label j t)) o (fun x => (F.hp x).le)
    (fun _ u => F.w j * (F.w d * f d j u.1 u.2)) (fun _ _ _ => rfl)
  refine Eq.trans ?_ ht
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem sampled_pair_aux (f : ∀ d j, R d × L d → R j × L j → ℝ) :
    let E := sampledExperiment F o T I J hJ
    let g := fun i : PairIndex X R L => f i.2.2.1 i.2.1 i.2.2.2.1 i.2.2.2.2
    (∑ i, E.auxPairs i * g i) =
      ∑ x, F.p x * ∑ j, F.w j * ∑ d, F.w d *
        ∑ u, F.auxiliary o x d u * ∑ v, F.auxiliary o x j v * f d j u v := by
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change F.p x * (F.w j * F.w d) * (F.auxiliary o x d u * F.auxiliary o x j v) *
    f d j u v = _
  ring

end SarnakK.PrimeTransfer
