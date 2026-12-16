module

public import SarnakK.RowBridgeSlots

/-!
# The cell penalty for bounded and clipped comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.CellLaw
open scoped Classical BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    {Z : (Σ s, I s) → Type} [∀ l, Fintype (Z l)]
    (r : ∀ l, Z l) (d : ∀ s, I s)

def restBound (Z : (Σ s, I s) → Type) [∀ l, Fintype (Z l)] (A : S → ℝ) : ℝ :=
  ∏ s, Real.exp (2 * ∑ i, (Fintype.card (Z ⟨s,i⟩) : ℝ)⁻¹) * A s /
    ((Fintype.card (I s) : ℝ) - 1)

variable [∀ l, Nontrivial (Z l)] [∀ s, Nontrivial (I s)]
    (A : S → ℝ) (hA : ∀ s i, (Fintype.card (Z ⟨s,i⟩) : ℝ) ≤ A s)

include hA in
omit [DecidableEq S] in
theorem restMark_bound (z : ∀ l, Z l) : restMark r d z ≤ restBound Z A :=
  Finset.prod_le_prod₀ (fun _ _ => U_nonneg _ _ _) fun s _ => U_cap _ _ _ (hA s)

omit [∀ l, Nontrivial (Z l)] [∀ s, Nontrivial (I s)] [∀ s, DecidableEq (I s)] in
theorem allMark_mixture (z : ∀ l, Z l) :
    allMark r z = ∏ s, RecordFit.mixture (fun _ => (Fintype.card (I s) : ℝ)⁻¹)
      (fun i => r ⟨s,i⟩) (fun i => z ⟨s,i⟩) := by
  unfold allMark selectedMark
  rw [expect_prod_coords (Z := I) (fun s i => hit (fun j => r ⟨s,j⟩) i (z ⟨s,i⟩))]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  rfl

include hA in
theorem allMark_second :
    (𝔼 z, (allMark r z)^2) ≤ ∏ s, (1 + A s / Fintype.card (I s)) := by
  let a (s : S) (_ : I s) := (Fintype.card (I s) : ℝ)⁻¹
  let F (s : S) := RecordFit.mixture (a s) (fun i => r ⟨s,i⟩)
  have ha (s : S) : ∑ i, a s i = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  refine le_trans (le_of_eq (Fintype.expect_equiv (slotEquiv Z)
    (fun z => (allMark r z)^2) (fun z => ∏ s, (F s (z s))^2) (fun z => ?_))) ?_
  · rw [allMark_mixture,Finset.prod_pow]
    rfl
  · rw [expect_prod_coords (fun s x => (F s x)^2)]
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
      fun s _ => RecordFit.mixture_second _ _ (ha s) (fun _ => by unfold a; positivity) ?_
    intro i
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hA s i) (by positivity)

end SarnakK.CellLaw
