module

public import SarnakK.RaisingBridgeFirst

/-!
# The off-diagonal observable

For distinct primes the two independent auxiliary samples have
expected pairing equal to the pairing of their conditional means.
For equal primes the observable is set to zero on both sides.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {X O V D : Type} [Fintype X] [Fintype D] [Fintype V] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) (o : X → O) {H : ℝ} (W : RowWords V R L H)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

def LabelData.frozenDistinct (a : X → D → V → ℂ) :=
  ∑ x, F.p x * ∑ j, F.w j * ∑ d, F.w d *
    (if d = j then 0 else blockCross (a x d) (a x j))

def RowWords.pairValue (d j : D) (u : R d × L d) (v : R j × L j) :=
  if d = j then 0 else blockCross (W.word d u) (W.word j v)

def RowWords.pairTest (i : PairIndex X R L) :=
  W.pairValue i.2.2.1 i.2.1 i.2.2.2.1 i.2.2.2.2

theorem RowWords.pair_actual :
    ∑ i, F.joint o i * W.pairTest i = F.frozenDistinct (W.raw F) :=
  sampled_pair_actual F o W.pairValue

theorem RowWords.pair_aux :
    ∑ i, (sampledExperiment F o T I J hJ).auxPairs i * W.pairTest i =
      F.frozenDistinct (W.mean F o) := by
  refine Eq.trans (sampled_pair_aux F o T I J hJ W.pairValue) ?_
  unfold LabelData.frozenDistinct
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d = j
  · simp [RowWords.pairValue,h]
  simp only [RowWords.pairValue,ite_eq_right h,RowWords.mean,blockCross_left,
    blockCross_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  ring

omit [Fintype X] [Fintype D] [∀ d, Fintype (L d)] in
theorem RowWords.pairTest_bound (hL : ∀ i, T.L i = overlapAt (blockOverlap W.q) i)
    (i : PairIndex X R L) : |W.pairTest i| ≤ H^2 * T.L i := by
  rw [hL]
  exact W.pair_bound _ _ _ _

theorem RowWords.frozen_change (hL : ∀ i, T.L i = overlapAt (blockOverlap W.q) i)
    (h : PairBounds (sampledExperiment F o T I J hJ)) :
    |F.frozenDistinct (W.raw F) - F.frozenDistinct (W.mean F o)| ≤
      H^2 * (sampledExperiment F o T I J hJ).pairLoss := by
  rw [← W.pair_actual F o, ← W.pair_aux F o T I J hJ]
  exact (sampledExperiment F o T I J hJ).pair_test h (sq_nonneg H)
    (W.pairTest_bound T hL)

end SarnakK.PrimeTransfer
