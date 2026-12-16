module

public import SarnakK.CellVariance

/-!
# The complete finite prefix distribution

First choose an initial divisor, then choose a cell independently
in each slot and a uniform first label in that cell. The second mark
uses all the other labels of the cell. Summing the resulting weights
over actual records gives the product to which the cell variance
estimate applies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped Classical BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)] {Z : ∀ s j, I s j → Type}
    [∀ s j i, Fintype (Z s j i)] [∀ s j i, Nontrivial (Z s j i)]
    (p : ∀ s, J s → ℝ) (r : ∀ s j i, Z s j i)
    {A : Type} [Fintype A] (a : A → ℝ)

def slotAtom (z : ∀ s j i, Z s j i) (s : S) (u : Σ j, I s j) : ℝ :=
  p s u.1 * U (r s u.1) u.2 (z s u.1) / Fintype.card (I s u.1)

omit [Fintype S] [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem slotAtom_sum (z : ∀ s j i, Z s j i) (s : S) :
    (∑ u, slotAtom p r z s u) = slot true (p s) (r s) (z s) := by
  rw [Fintype.sum_sigma,slot]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ i, p s j * U (r s j) i (z s j) / Fintype.card (I s j)) =
    p s j * (𝔼 i, U (r s j) i (z s j))
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_div,← Finset.mul_sum,← mul_div_assoc]

def prefixAtom (z : ∀ s j i, Z s j i) (u : A × (∀ s, Σ j, I s j)) : ℝ :=
  a u.1 * ∏ s, slotAtom p r z s (u.2 s)

omit [∀ s, DecidableEq (J s)] [∀ s j, Nontrivial (I s j)]
    [∀ s j i, Nontrivial (Z s j i)] in
theorem prefixAtom_sum (ha : ∑ x, a x = 1) (z : ∀ s j i, Z s j i) :
    (∑ u, prefixAtom p r a z u) = ∏ s, slot true (p s) (r s) (z s) := by
  rw [Fintype.sum_prod_type]
  simp only [prefixAtom,← Finset.mul_sum,← Finset.sum_mul,ha,one_mul]
  rw [← Fintype.prod_sum (slotAtom p r z)]
  exact Finset.prod_congr rfl fun s _ => slotAtom_sum p r z s

set_option maxHeartbeats 1000000 in
theorem prefixAtom_variance (ha : ∑ x, a x = 1) (d η : S → ℝ)
    (hp : ∀ s, ∑ j, p s j = 1) (hp₀ : ∀ s j, 0 ≤ p s j)
    (hd : ∀ s, 0 ≤ d s) (hη : ∀ s, 0 ≤ η s)
    (hatom : ∀ s j i, p s j * Fintype.card (Z s j i) ≤ d s * Fintype.card (I s j))
    (hrecip : ∀ s j, ∑ i, (Fintype.card (Z s j i) : ℝ)⁻¹ ≤ η s)
    (hcost : ∑ s, (d s + 4 * η s) ≤ 1/2)
    {X B : Type} [Fintype X] [Fintype B] (E : X ≃ (∀ s j i, Z s j i))
    (F : B ≃ A × (∀ s, Σ j, I s j)) (w : X → B → ℝ)
    (hw : ∀ x b, w x b = prefixAtom p r a (E x) (F b)) :
    (𝔼 x, ((∑ b, w x b) - 1)^2) ≤ 2 * ∑ s, (d s + 4 * η s) := by
  have hv := mixed_mark_variance (fun _ => true) p r d η hp hp₀ hd hη hatom
    (fun s _ => hrecip s) hcost
  refine le_trans (le_of_eq (Fintype.expect_equiv E _ _ ?_)) hv
  intro x
  have he : ∑ b, w x b = ∑ u, prefixAtom p r a (E x) u :=
    Fintype.sum_equiv F _ _ (hw x)
  rw [he,prefixAtom_sum p r a ha]

end SarnakK.CellLaw
