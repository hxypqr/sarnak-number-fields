module

public import SarnakK.RaisingBridgeObservables
public import SarnakK.RaisingBridgeBlock

/-!
# Row words of the finite block experiment

Multiplication by the residue mark recovers the sparse pushed word.
In the auxiliary mean each site sees exactly one residue and its
conditional word. The bound on the unmarked row therefore survives.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {X O V D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

structure RowWords {D : Type} (V : Type) (R L : D → Type) (H : ℝ) where
  q : ∀ d, V → R d
  decode : ∀ d, R d × L d → V → ℂ
  bound : ∀ d u v, ‖decode d u v‖ ≤ H

variable (F : LabelData X R L) (o : X → O) {H : ℝ} (W : RowWords V R L H)

def RowWords.word (d : D) (u : R d × L d) (v : V) : ℂ :=
  rowMark W.q d u.1 v • W.decode d u v

def RowWords.mean (x : X) (d : D) : V → ℂ :=
  ∑ u, F.auxiliary o x d u • W.word d u

def RowWords.average (x : X) : V → ℂ :=
  ∑ d, F.w d • W.mean F o x d

omit [Fintype D] [∀ d, Fintype (L d)] in
theorem RowWords.word_bound (d : D) (u : R d × L d) (v : V) :
    ‖W.word d u v‖ ≤ rowMark W.q d u.1 v * H := by
  rw [RowWords.word,norm_smul,Real.norm_eq_abs,abs_of_nonneg (rowMark_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (W.bound d u v) (rowMark_nonneg _ _ _ _)

theorem LabelData.auxiliary_nonneg (x : X) (d : D) (u : R d × L d) :
    0 ≤ F.auxiliary o x d u := by
  exact mul_nonneg (F.hu d u.1).le
    (conditionalRow_nonneg F.p (F.b d) (F.a d) o (F.fallback d) F.hp x u.1 u.2)

theorem LabelData.mark_mean (hu : F.u = uniformResidue R) (x : X) (d : D) (v : V) :
    ∑ u, F.auxiliary o x d u * rowMark W.q d u.1 v = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [LabelData.auxiliary, ← Finset.sum_mul, ← Finset.mul_sum, conditionalRow_sum,
    mul_one,hu,rowMark_mean]

theorem RowWords.mean_bound (hu : F.u = uniformResidue R) (x : X) (d : D) (v : V) :
    ‖W.mean F o x d v‖ ≤ H := by
  rw [RowWords.mean, Finset.sum_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ u, F.auxiliary o x d u * (rowMark W.q d u.1 v * H) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (F.auxiliary_nonneg o x d u)]
      exact mul_le_mul_of_nonneg_left (W.word_bound d u v) (F.auxiliary_nonneg o x d u)
    _ = _ := by simp only [← mul_assoc,← Finset.sum_mul,F.mark_mean o W hu,one_mul]

theorem RowWords.mean_congr {x y : X} (h : o x = o y) (d : D) :
    W.mean F o x d = W.mean F o y d := by
  unfold RowWords.mean
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [LabelData.auxiliary,conditionalRow,posterior_congr F.p _ o h]

theorem RowWords.average_congr {x y : X} (h : o x = o y) :
    W.average F o x = W.average F o y :=
  Finset.sum_congr rfl fun d _ => congrArg (F.w d • ·) (W.mean_congr F o h d)

end SarnakK.PrimeTransfer
