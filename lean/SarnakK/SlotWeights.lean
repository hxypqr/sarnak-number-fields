module

public import SarnakK.CellVariance

/-!
# Prime slots sampled by nominal norm

The mass of a cell before normalization is its cardinality divided
by its nominal norm. For each label the actual norm lies between the
nominal norm and twice that value. The lower bound on the total mass
and the upper bound on individual cell masses are explicit hypotheses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

section Weights

variable {J : Type} (I : J → Type) [∀ j, Fintype (I j)] (x : J → ℝ)

def cellMass (j : J) : ℝ := Fintype.card (I j) / x j

variable [Fintype J]

def slotWeights (j : J) : ℝ := cellMass I x j / ∑ k, cellMass I x k

theorem weight_bounds {Z : ∀ j, I j → Type} [∀ j i, Fintype (Z j i)]
    {v : ℝ} (hv : 0 < v) (hx : ∀ j, 0 < x j) (hm : v ≤ ∑ j, cellMass I x j)
    (hi : ∀ j i, (Fintype.card (Z j i) : ℝ) ≤ 2 * x j) :
    (∑ j, slotWeights I x j) = 1 ∧ (∀ j, 0 ≤ slotWeights I x j) ∧
      ∀ j i, slotWeights I x j * Fintype.card (Z j i) ≤ (2/v) * Fintype.card (I j) := by
  let V := ∑ k, cellMass I x k
  have hV : 0 < V := hv.trans_le hm
  have hw (j : J) : 0 ≤ slotWeights I x j :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (hx j).le) hV.le
  refine ⟨?_, hw, ?_⟩
  · unfold slotWeights
    rw [← Finset.sum_div, div_self hV.ne']
  intro j i
  calc
    _ ≤ slotWeights I x j * (2 * x j) := mul_le_mul_of_nonneg_left (hi j i) (hw j)
    _ = (2 / V) * (cellMass I x j * x j) := by
      change cellMass I x j / V * (2 * x j) = _
      ring
    _ = (2 / V) * Fintype.card (I j) := by rw [cellMass, div_mul_cancel₀ _ (hx j).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hv hm)
      (Nat.cast_nonneg _)

omit [Fintype J] in
theorem reciprocal_bound {Z : ∀ j, I j → Type} [∀ j i, Fintype (Z j i)]
    (hx : ∀ j, 0 < x j) (hl : ∀ j i, x j ≤ (Fintype.card (Z j i) : ℝ)) (j : J) :
    ∑ i, (Fintype.card (Z j i) : ℝ)⁻¹ ≤ cellMass I x j := by
  calc
    _ ≤ ∑ _i : I j, 1 / x j := Finset.sum_le_sum (fun i _ => by
      rw [← one_div]
      exact one_div_le_one_div_of_le (hx j) (hl j i))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cellMass]; ring

end Weights

/-- The mixed mark estimate for the manuscript's cell probabilities.
The bit b selects the second-label mark U or the first-label hit in
each slot. The index S may be any chosen subset of the available slots. -/
theorem nominal_mark_variance {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] {Z : ∀ s j, I s j → Type}
    [∀ s j i, Fintype (Z s j i)] [∀ s j i, Nontrivial (Z s j i)]
    (b : S → Bool) (x : ∀ s, J s → ℝ) (r : ∀ s j i, Z s j i) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Fintype.card (Z s j i) : ℝ))
    (hi : ∀ s j i, (Fintype.card (Z s j i) : ℝ) ≤ 2 * x s j)
    (hc : ∀ s, b s = true → ∀ j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12) :
    (𝔼 z : (∀ s j i, Z s j i),
      ((∏ s, slot (b s) (slotWeights (I s) (x s)) (r s) (z s)) - 1)^2) ≤
      12 * ∑ s, (v s)⁻¹ := by
  have hw (s : S) := weight_bounds (I s) (x s) (Z := Z s) (hv s) (hx s) (hm s) (hi s)
  have hsum : ∑ s, (2 / v s + 4 * (v s)⁻¹) = 6 * ∑ s, (v s)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hcost : ∑ s, (2 / v s + 4 * (v s)⁻¹) ≤ 1/2 := by
    rw [hsum]
    linarith only [hsmall]
  refine (mixed_mark_variance b (fun s => slotWeights (I s) (x s)) r
    (fun s => 2 / v s) (fun s => (v s)⁻¹) (fun s => (hw s).1) (fun s => (hw s).2.1)
    (fun s => div_nonneg (by norm_num) (hv s).le) (fun s => (inv_pos.mpr (hv s)).le)
    (fun s => (hw s).2.2) (fun s hb j =>
      (reciprocal_bound (I s) (x s) (Z := Z s) (hx s) (hl s) j).trans (hc s hb j))
    hcost).trans_eq ?_
  rw [hsum]
  ring

end SarnakK.CellLaw
