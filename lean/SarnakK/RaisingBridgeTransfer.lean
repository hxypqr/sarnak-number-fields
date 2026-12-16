module

public import SarnakK.RaisingBridgeOffDiagonal
public import SarnakK.RaisingBridgeRestore

/-!
# Returning scaled block tests to the lifting experiment

The common scale is the mass of the frozen block measure. Only
the change of spatial weights is left in the error terms supplied
to these lemmas.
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

variable {s g z A C a b : ℝ}

theorem sample_scaled {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (E : LiftExperiment ι κ ν) (f : κ → ℝ) {U : ℝ} (hf : ∀ i, |f i| ≤ U)
    (hs : 0 ≤ s) (hg : s * U ≤ g)
    (h : |a - s * E.actualMean f| + |b - s * E.auxMean f| ≤ z) :
    SingleSample E g z a b := by
  refine ⟨fun i => s * f i,fun i => ?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (hf i) hs).trans hg
  simpa only [LiftExperiment.actualMean,LiftExperiment.auxMean,Finset.mul_sum,
    mul_left_comm s] using h

theorem RowWords.first_sample [Nonempty V] (hc : BlockCounts W.q A C)
    (c : X → V → ℂ) (hc₁ : ∀ x y, o x = o y → c x = c y) (hc₂ : ∀ x v, ‖c x v‖ ≤ H)
    (hs : 0 ≤ s) (hg : s * (H ^ 2 * C) ≤ g)
    (h : |a - s * F.frozen (F.combine (W.raw F)) c| + |b - s * F.frozen (W.average F o) c| ≤ z) :
    SingleSample (sampledExperiment F o T I J hJ) g z a b := by
  rw [← W.first_actual F o T I J hJ c hc₁,← W.first_aux F o T I J hJ c] at h
  exact sample_scaled _ (W.firstTest c) (fun i => W.single_bound hc (c i.1) (hc₂ i.1)
    i.2.1 i.2.2) hs hg h

theorem RowWords.mark_sample [Nonempty V] (hc : BlockCounts W.q A C)
    (hu : F.u = uniformResidue R)
    (c : X → V → ℂ) (hc₁ : ∀ x y, o x = o y → c x = c y) (hc₂ : ∀ x v, ‖c x v‖ ≤ H)
    (hs : 0 ≤ s) (hg : s * (H ^ 2 * C) ≤ g)
    (h : |a - s * F.frozen (F.combine (W.marked F c)) c| + |b - s * F.frozen c c| ≤ z) :
    SingleSample (sampledExperiment F o T I J hJ) g z a b := by
  rw [← W.mark_actual F o T I J hJ c hc₁,← W.mark_aux F o T I J hJ hu c] at h
  exact sample_scaled _ (W.markTest c) (W.markTest_bound hc c hc₂) hs hg h

theorem RowWords.pair_sample (hL : ∀ i, T.L i = overlapAt (blockOverlap W.q) i)
    (hs : 0 ≤ s) (hg : s * H ^ 2 ≤ g)
    (h : |a - s * F.frozenDistinct (W.raw F)| + |b - s * F.frozenDistinct (W.mean F o)| ≤ z) :
    PairSample (sampledExperiment F o T I J hJ) g z a b := by
  let E := sampledExperiment F o T I J hJ
  refine ⟨fun i => s * W.pairTest i,fun i => ?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hs]
    refine le_trans (mul_le_mul_of_nonneg_left (W.pairTest_bound T hL i) hs) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (T.hL i)
  rw [← W.pair_actual F o,← W.pair_aux F o T I J hJ] at h
  change |a - ∑ i, F.joint o i * (s * W.pairTest i)| + |b - ∑ i, E.auxPairs i * (s * W.pairTest i)| ≤ z
  simpa only [Finset.mul_sum,mul_left_comm s] using h

end SarnakK.PrimeTransfer
