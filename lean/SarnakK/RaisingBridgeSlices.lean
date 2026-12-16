module

public import SarnakK.RaisingBridgeLocalFit

/-!
# Restrictions of a conditional mean to its residue slices

On a prescribed slice the mark cancels the uniform probability.
Only the posterior mixture of the decoded words remains. A local
cost bound for each dictionary word therefore passes to the mean.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information
open scoped Classical

variable {X O V D : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

abbrev Slice (q : ∀ d, V → R d) (d : D) (r : R d) := {v : V // q d v = r}

def sliceWord (q : ∀ d, V → R d) (d : D) (r : R d) (a : V → ℂ) (v : Slice q d r) :=
  a v.val

variable (F : LabelData X R L) (o : X → O) {H : ℝ} (W : RowWords V R L H)

theorem RowWords.slice_mean (hu : F.u = uniformResidue R) (x : X) (d : D) (r : R d) :
    sliceWord W.q d r (W.mean F o x d) =
      ∑ j, conditionalRow F.p (F.b d) (F.a d) o (F.fallback d) x r j •
        sliceWord W.q d r (W.decode d (r,j)) := by
  let _ : Nonempty (R d) := ⟨r⟩
  have hn : 0 < (Fintype.card (R d) : ℝ) := by positivity
  have hm : F.u d r * (Fintype.card (R d) : ℝ) = 1 := by
    rw [hu,uniformResidue,inv_mul_cancel₀ hn.ne']
  funext v
  rw [sliceWord,RowWords.mean,Finset.sum_apply,Fintype.sum_prod_type,Finset.sum_eq_single r]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,LabelData.auxiliary,RowWords.word,rowMark,ite_eq_left v.property,
      sliceWord,smul_smul]
    rw [mul_right_comm,hm,one_mul]
  · intro s _ hs
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : W.q d v.val ≠ s := fun h => hs (h.symm.trans v.property)
    simp only [Pi.smul_apply,RowWords.word,rowMark,ite_eq_right he,zero_smul,smul_zero]
  · simp

theorem RowWords.slice_cost (hu : F.u = uniformResidue R)
    (U : ∀ d r, Set (Slice W.q d r → ℂ))
    (hw : ∀ d r j, WaveCost (U d r) H (sliceWord W.q d r (W.decode d (r,j))))
    (x : X) (d : D) (r : R d) :
    WaveCost (U d r) H (sliceWord W.q d r (W.mean F o x d)) := by
  rw [W.slice_mean F o hu]
  have h := WaveCost.weighted Finset.univ
    (conditionalRow F.p (F.b d) (F.a d) o (F.fallback d) x r)
    (fun j => sliceWord W.q d r (W.decode d (r,j)))
    (fun j _ => conditionalRow_nonneg _ _ _ _ _ F.hp _ _ j)
    (fun j _ => hw d r j)
  rw [conditionalRow_sum,one_mul] at h
  exact h

end SarnakK.PrimeTransfer
