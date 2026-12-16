module

public import SarnakK.RaisingBridgeBilinear

/-!
# Single-label observables for the original and auxiliary words

Averaging the decoded word gives the conditional mean in the first
test. Averaging the residue mark alone gives the original frozen
comparison word in the second test.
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

def LabelData.frozen (a b : X → V → ℂ) :=
  ∑ x, F.p x * blockCross (a x) (b x)

def LabelData.combine (a : X → D → V → ℂ) (x : X) : V → ℂ :=
  ∑ d, F.w d • a x d

def RowWords.raw (x : X) (d : D) := W.word d (F.label d x)

def RowWords.mark (b : V → ℂ) (d : D) (u : R d × L d) (v : V) :=
  rowMark W.q d u.1 v • b v

def RowWords.marked (b : X → V → ℂ) (x : X) (d : D) := W.mark (b x) d (F.label d x)

def RowWords.firstTest (b : X → V → ℂ) (i : LabelIndex X R L) :=
  blockCross (W.word i.2.1 i.2.2) (b i.1)

def RowWords.markTest (b : X → V → ℂ) (i : LabelIndex X R L) :=
  blockCross (W.mark (b i.1) i.2.1 i.2.2) (b i.1)

theorem RowWords.first_actual (b : X → V → ℂ) (hb : ∀ x y, o x = o y → b x = b y) :
    (sampledExperiment F o T I J hJ).actualMean (W.firstTest b) =
      F.frozen (F.combine (W.raw F)) b := by
  rw [sampled_actual]
  · simp only [LabelData.frozen,LabelData.combine,blockCross_left,RowWords.firstTest,RowWords.raw]
  intro x y h d u
  simp only [RowWords.firstTest,hb x y h]

theorem RowWords.first_aux (b : X → V → ℂ) :
    (sampledExperiment F o T I J hJ).auxMean (W.firstTest b) =
      F.frozen (W.average F o) b := by
  rw [sampled_aux]
  simp only [LabelData.frozen,RowWords.average,RowWords.mean,blockCross_left,RowWords.firstTest]

theorem RowWords.mark_actual (b : X → V → ℂ) (hb : ∀ x y, o x = o y → b x = b y) :
    (sampledExperiment F o T I J hJ).actualMean (W.markTest b) =
      F.frozen (F.combine (W.marked F b)) b := by
  rw [sampled_actual]
  · simp only [LabelData.frozen,LabelData.combine,blockCross_left,RowWords.markTest,RowWords.marked]
  intro x y h d u
  simp only [RowWords.markTest,hb x y h]

omit [Fintype V] in
theorem RowWords.mark_mean (hu : F.u = uniformResidue R) (x : X) (b : V → ℂ) (d : D) :
    ∑ u, F.auxiliary o x d u • W.mark b d u = b := by
  funext v
  simp only [Finset.sum_apply,Pi.smul_apply,RowWords.mark,smul_smul,
    ← Finset.sum_smul,F.mark_mean o W hu,one_smul]

theorem RowWords.mark_aux (hu : F.u = uniformResidue R) (b : X → V → ℂ) :
    (sampledExperiment F o T I J hJ).auxMean (W.markTest b) = F.frozen b b := by
  rw [sampled_aux]
  unfold LabelData.frozen
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [RowWords.markTest,← blockCross_left,W.mark_mean F o hu,
    ← Finset.sum_smul,F.wSum,one_smul]

omit [Fintype X] [Fintype D] [∀ d, Fintype (L d)] in
theorem RowWords.markTest_bound [Nonempty V] {A C : ℝ} (hc : BlockCounts W.q A C)
    (b : X → V → ℂ) (hb : ∀ x v, ‖b x v‖ ≤ H) (i : LabelIndex X R L) :
    |W.markTest b i| ≤ H^2 * C := by
  let W' : RowWords V R L H := ⟨W.q, fun _ _ => b i.1, fun _ _ => hb i.1⟩
  exact W'.single_bound hc (b i.1) (hb i.1) i.2.1 i.2.2

end SarnakK.PrimeTransfer
