module

public import SarnakK.LawEntropyCells
public import SarnakK.LawEntropyDictionary

/-!
# Public row masses for a fixed tuple of prime cells

The old site weight W includes the common normalization by volume.
After summation over the row labels it acquires exactly the new product
of L marks. A geometric one-intersection assumption is only needed for
the off-diagonal information budget, not for normalization or the cap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open SarnakK.Information
open scoped Classical

variable {B V S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)]
    {Z : ∀ s, I s → Type} [∀ s i, Fintype (Z s i)] [∀ s i, Nontrivial (Z s i)]
    (a : ∀ s i, Z s i) (z : B → V → ∀ s i, Z s i) (W : B → V → ℝ)

def stageWeights (b : B) (v : V) (d : ∀ s, I s) : ℝ :=
  W b v * stageRow a (z b v) d

def stageBound (Z : ∀ s, I s → Type) [∀ s i, Fintype (Z s i)]
    (M : ℝ) (A : S → ℝ) (d : ∀ s, I s) : ℝ :=
  M * ((∏ s, (Fintype.card (Z s (d s)) : ℝ) *
    (Real.exp (2 * ∑ i, (Fintype.card (Z s i) : ℝ)⁻¹) * A s /
      ((Fintype.card (I s) : ℝ) - 1))) / Fintype.card (∀ s, I s))

omit [∀ s, Nontrivial (I s)] in
theorem stageWeights_nonneg (hw : ∀ b v, 0 ≤ W b v)
    (b : B) (v : V) (d : ∀ s, I s) :
    0 ≤ stageWeights a z W b v d :=
  mul_nonneg (hw b v) (stageRow_nonneg a (z b v) d)

omit [∀ s, Nontrivial (I s)] [∀ s i, Nontrivial (Z s i)] in
theorem stageWeights_sum (b : B) (v : V) :
    siteMass (stageWeights a z W) b v = W b v * ∏ s, L (a s) (z b v s) := by
  simp only [siteMass,stageWeights,← Finset.mul_sum,stageRow_sum]

theorem stageWeights_cap (hw : ∀ b v, 0 ≤ W b v)
    (b : B) (v : V) (d : ∀ s, I s) :
    rowFraction (stageWeights a z W) b v d ≤ ((2:ℝ) ^ Fintype.card S)⁻¹ := by
  rw [rowFraction,stageWeights_sum,stageWeights]
  have hm : 0 ≤ W b v * ∏ s, L (a s) (z b v s) :=
    mul_nonneg (hw b v) (Finset.prod_nonneg fun s _ => L_nonneg _ _)
  rcases hm.eq_or_lt with he|he
  · rw [← he,div_zero]
    positivity
  rw [div_le_iff₀ he,le_inv_mul_iff₀ (by positivity : (0:ℝ) < 2 ^ Fintype.card S),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (stageRow_cap a (z b v) d) (hw b v)

theorem stageWeights_bound {M : ℝ} (hM : 0 ≤ M) (hW : ∀ b v, W b v ≤ M)
    (A : S → ℝ) (hA : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ A s)
    (b : B) (v : V) (d : ∀ s, I s) :
    stageWeights a z W b v d ≤ stageBound Z M A d :=
  mul_le_mul (hW b v) (stageRow_upper a (z b v) d A hA) (stageRow_nonneg _ _ _) hM

theorem stageBound_nonneg {M : ℝ} (hM : 0 ≤ M)
    (A : S → ℝ) (hA : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ A s)
    (d : ∀ s, I s) : 0 ≤ stageBound Z M A d := by
  let r : ∀ s i, Z s i := fun s i => Classical.arbitrary (Z s i)
  exact mul_nonneg hM ((stageRow_nonneg r r d).trans (stageRow_upper r r d A hA))

def rowHits (b : B) (v : V) (d : ∀ s, I s) : Prop := ∀ s, z b v s (d s) = a s (d s)

omit [∀ s, Nontrivial (I s)] [∀ s i, Nontrivial (Z s i)] in
theorem stageWeights_hit {b : B} {v : V} {d : ∀ s, I s}
    (hn : stageWeights a z W b v d ≠ 0) : rowHits a z b v d := by
  have hd := (mul_ne_zero_iff.mp hn).2
  have hp : (∏ s, first (a s) (d s) (z b v s)) ≠ 0 :=
    fun h => hd (by rw [stageRow,h,zero_div])
  intro s
  by_contra h
  have hh := Finset.prod_ne_zero_iff.mp hp s (Finset.mem_univ _)
  exact hh (by simp [first,hit,h])

omit [∀ s, Nontrivial (I s)] [∀ s i, Nontrivial (Z s i)] in
theorem stageWeights_overlap
    (hg : ∀ b d j, d ≠ j → Set.Subsingleton {v | rowHits a z b v d ∧ rowHits a z b v j})
    (b : B) (d j : ∀ s, I s) (hne : d ≠ j) :
    Set.Subsingleton {v | stageWeights a z W b v d ≠ 0 ∧ stageWeights a z W b v j ≠ 0} := by
  intro v hv t ht
  exact hg b d j hne ⟨stageWeights_hit a z W hv.1,stageWeights_hit a z W hv.2⟩
    ⟨stageWeights_hit a z W ht.1,stageWeights_hit a z W ht.2⟩

end SarnakK.CellLaw
