module

public import SarnakK.RaisingBridgePairs
public import SarnakK.RaisingBridgeResidues

/-!
# The finite change of law in the raising step

One experiment supplies the estimates for every observable of a single
label and every observable of a label pair. The latter needs a bound
relative to the overlap, which need not be uniformly bounded as the
number of labels grows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

structure LiftExperiment (ι κ ν : Type) [Fintype ι] [Fintype κ] [Fintype ν] where
  left : ι → κ
  right : ι → κ
  residue : κ → ν
  kernel : κ → ℝ
  base : ν → ℝ
  actual : ν → ℝ
  uniform : ν → ℝ
  pairs : ι → ℝ
  weight : ι → ℝ
  overlap : ι → ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  M : ℝ
  I : ℝ
  D : ℝ
  hA : 0 ≤ A
  hC : 0 ≤ C
  hk : ∀ x, 0 ≤ kernel x
  hk1 : ∀ y, rowLoad residue kernel y = 1
  hm : ∀ y, 0 ≤ base y
  hp : ∀ y, 0 ≤ actual y
  hu : ∀ y, 0 < uniform y
  h₁ : ∑ y, base y * actual y = 1
  h₂ : ∑ y, base y * uniform y = 1
  deficit : ∑ y, base y * (actual y * log (actual y / uniform y)) ≤ D
  hw : ∀ i, 0 ≤ weight i
  hP : ∀ i, 0 ≤ pairs i
  hL : ∀ i, 0 ≤ overlap i
  hLA : ∀ i, overlap i ≤ A

variable (E : LiftExperiment ι κ ν)

def LiftExperiment.labelWeight (x : κ) := E.base (E.residue x)
def LiftExperiment.labelLaw (x : κ) := E.actual (E.residue x) * E.kernel x
def LiftExperiment.auxLaw (x : κ) := E.uniform (E.residue x) * E.kernel x
def LiftExperiment.independent := productLabel E.weight E.left E.right E.labelLaw
def LiftExperiment.auxPairs := productLabel E.weight E.left E.right E.auxLaw

structure PairBounds (E : LiftExperiment ι κ ν) : Prop where
  ac : ∀ i, 0 < E.pairs i → 0 < E.independent i
  mass : ∑ i, E.pairs i = ∑ i, E.independent i
  left : rowSecondMoment E.left (fun i => E.overlap i * E.pairs i)
    E.labelWeight E.labelLaw E.B
  right : rowSecondMoment E.right (fun i => E.overlap i * E.pairs i)
    E.labelWeight E.labelLaw E.B
  auxLeft : ∀ x, rowLoad E.left (fun i => E.overlap i * E.weight i * E.auxLaw (E.right i)) x ≤
    E.C * E.labelWeight x
  auxRight : ∀ x, rowLoad E.right (fun i => E.overlap i * E.weight i * E.auxLaw (E.left i)) x ≤
    E.C * E.labelWeight x
  average : ∑ i, E.overlap i * (E.pairs i + E.auxPairs i) ≤ E.M
  information : ∑ i, E.pairs i * log (E.pairs i / E.independent i) ≤ E.I

def LiftExperiment.singleLoss := √(4 * E.D)

def LiftExperiment.pairLoss :=
  2 * √(E.singleLoss * E.B) + 2 * E.C * E.singleLoss + √(E.M * (2 * E.A * E.I))

theorem LiftExperiment.single_change :
    ∑ x, E.labelWeight x * |E.labelLaw x - E.auxLaw x| ≤ E.singleLoss :=
  label_variation E.residue E.kernel E.base E.actual E.uniform E.hk E.hk1 E.hm E.hp E.hu
    E.h₁ E.h₂ E.deficit

theorem LiftExperiment.pair_change (h : PairBounds E) :
    ∑ i, E.overlap i * |E.pairs i - E.auxPairs i| ≤ E.pairLoss := by
  refine (pair_comparison E.left E.right E.weight E.pairs E.overlap
    E.labelWeight E.labelLaw E.auxLaw E.hA E.hC E.hw E.hP (fun x => E.hm (E.residue x))
    (fun x => mul_nonneg (E.hp _) (E.hk x)) (fun x => mul_nonneg (E.hu _).le (E.hk x))
    E.hL E.hLA h.ac h.mass E.single_change h.left h.right h.auxLeft h.auxRight
    h.average h.information).trans_eq ?_
  unfold LiftExperiment.pairLoss
  ring

def LiftExperiment.actualMean (f : κ → ℝ) := ∑ x, E.labelWeight x * E.labelLaw x * f x
def LiftExperiment.auxMean (f : κ → ℝ) := ∑ x, E.labelWeight x * E.auxLaw x * f x

theorem LiftExperiment.single_test {f : κ → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hf : ∀ x, |f x| ≤ G) :
    |E.actualMean f - E.auxMean f| ≤ G * E.singleLoss :=
  variation_test E.labelWeight E.labelLaw E.auxLaw f (fun x => E.hm (E.residue x)) hG hf E.single_change

theorem LiftExperiment.pair_test (h : PairBounds E) {f : ι → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hf : ∀ i, |f i| ≤ G * E.overlap i) :
    |(∑ i, E.pairs i * f i) - ∑ i, E.auxPairs i * f i| ≤ G * E.pairLoss := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (E.pair_change h) hG))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, abs_mul, ← mul_assoc, mul_comm (G * _)]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end SarnakK.PrimeTransfer
