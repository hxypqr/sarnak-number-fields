module

public import SarnakK.CellLaw

/-!
# The maximal conditional row probability for several two-hit cells

Apply the one-cell conditional identity to an indicator of the first
label. Multiplying the bounds gives the factor 2 to the minus number
of slots. The estimate also holds on a configuration of weight zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

section Single
variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nontrivial (Z i)]
    (a z : ∀ i, Z i)

omit [Nontrivial I] in
theorem first_nonneg (i : I) : 0 ≤ first a i z := by
  refine mul_nonneg ?_ (U_nonneg a i z)
  unfold hit
  split <;> positivity

theorem first_half (i : I) : 2 * first a i z ≤ ∑ j, first a j z := by
  by_cases hz : L a z = 0
  · have he : ∑ j, first a j z = 0 := by
      rw [L,Fintype.expect_eq_sum_div_card] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hi : first a i z ≤ 0 := (Finset.single_le_sum (f := fun j => first a j z)
      (fun j _ => first_nonneg a z j) (Finset.mem_univ i)).trans_eq he
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hi
  obtain ⟨r,s,hrs,h⟩ := (L_support a z).mp hz
  let f (j : I) : ℝ := if j = i then 1 else 0
  have hsum : f r + f s ≤ 1 := by
    by_cases hr : r = i
    · have hs : s ≠ i := hr ▸ hrs.symm
      simp [f,hr,hs]
    · by_cases hs : s = i <;> simp [f,hr,hs]
  have he : (∑ j, first a j z * f j) = first a i z := by
    simp [f]
  have hcond := first_conditional a hrs z h f
  rw [Fintype.expect_eq_sum_div_card,he,L,Fintype.expect_eq_sum_div_card] at hcond
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hx : first a i z = (∑ j, first a j z) * ((f r + f s) / 2) := by
    rw [div_mul_eq_mul_div] at hcond
    exact (div_left_inj' hn).mp hcond
  rw [hx]
  have hm : 0 ≤ ∑ j, first a j z := Finset.sum_nonneg fun j _ => first_nonneg a z j
  linarith only [mul_le_mul_of_nonneg_left hsum hm]

end Single

variable {S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)]
    {Z : ∀ s, I s → Type} [∀ s i, Fintype (Z s i)] [∀ s i, Nontrivial (Z s i)]
    (a z : ∀ s i, Z s i)

def stageRow (d : ∀ s, I s) : ℝ :=
  (∏ s, first (a s) (d s) (z s)) / Fintype.card (∀ s, I s)

omit [∀ s, Nontrivial (I s)] in
theorem stageRow_nonneg (d : ∀ s, I s) : 0 ≤ stageRow a z d :=
  div_nonneg (Finset.prod_nonneg fun s _ => first_nonneg (a s) (z s) (d s))
    (Nat.cast_nonneg _)

omit [∀ s, Nontrivial (I s)] [∀ s i, Nontrivial (Z s i)] in
theorem stageRow_sum : (∑ d, stageRow a z d) = ∏ s, L (a s) (z s) := by
  have h := expect_prod_coords (Z := I) (fun s i => first (a s) i (z s))
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div] at h
  exact h

theorem stageRow_cap (d : ∀ s, I s) :
    (2:ℝ) ^ Fintype.card S * stageRow a z d ≤ ∏ s, L (a s) (z s) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun s _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (first_nonneg (a s) (z s) (d s)))
    (fun s _ => first_half (a s) (z s) (d s))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.prod_sum (fun s i => first (a s) i (z s))] at h
  rw [← stageRow_sum a z,stageRow,← mul_div_assoc]
  simp only [stageRow,← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem stageRow_upper (d : ∀ s, I s) (B : S → ℝ)
    (hB : ∀ s i, (Fintype.card (Z s i) : ℝ) ≤ B s) :
    stageRow a z d ≤
      (∏ s, (Fintype.card (Z s (d s)) : ℝ) *
        (Real.exp (2 * ∑ i, (Fintype.card (Z s i) : ℝ)⁻¹) * B s /
          ((Fintype.card (I s) : ℝ) - 1))) / Fintype.card (∀ s, I s) := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.prod_le_prod₀ (fun s _ => first_nonneg (a s) (z s) (d s)) (fun s _ => ?_)
  have hh : hit (a s) (d s) (z s (d s)) ≤ (Fintype.card (Z s (d s)) : ℝ) := by
    unfold hit
    split <;> simp
  exact mul_le_mul hh (U_cap (a s) (d s) (z s) (hB s))
    (U_nonneg _ _ _) (Nat.cast_nonneg _)

end SarnakK.CellLaw
