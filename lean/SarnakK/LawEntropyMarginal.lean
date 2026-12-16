module

public import SarnakK.LawEntropyCells

/-!
# Preservation of the old mean by a fresh batch of cells

The new residue labels can be indexed by one disjoint union. Their
uniform joint law becomes a product over the slots after regrouping.
A site translates each residue by its own prescribed amount.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped BigOperators Classical

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)]
    {Z : ∀ s, I s → Type} [∀ s i, Fintype (Z s i)] [∀ s i, Nontrivial (Z s i)]
    [∀ s i, AddGroup (Z s i)]

def slotEquiv (Q : (Σ s, I s) → Type) : (∀ l, Q l) ≃ (∀ s i, Q ⟨s,i⟩) where
  toFun z s i := z ⟨s,i⟩
  invFun z l := z l.1 l.2
  left_inv z := by funext l; rcases l with ⟨s,i⟩; rfl
  right_inv _ := rfl

theorem stage_mean (a x : ∀ s i, Z s i) :
    (𝔼 z : (∀ s i, Z s i), ∏ s, L (a s) (z s + x s)) = 1 := by
  have hm (s : S) : (𝔼 y, L (a s) (y + x s)) = 1 :=
    (Fintype.expect_equiv (Equiv.addRight (x s)) _ (L (a s)) (fun _ => rfl)).trans
      (L_mean (a s))
  rw [expect_prod_coords (fun s y => L (a s) (y + x s))]
  exact Finset.prod_eq_one fun s _ => hm s

theorem stage_mean_sites (a : ∀ s i, Z s i) (x : V → ∀ s i, Z s i) (W : V → ℝ) :
    (𝔼 z : (∀ s i, Z s i), ∑ v, W v * ∏ s, L (a s) (z s + x v s)) = ∑ v, W v := by
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_expect,stage_mean a (x v),mul_one]

theorem public_stage_mean {T : Type} [Fintype T]
    {Q : (Σ s, I s) → Type} [∀ l, AddGroup (Q l)] [∀ l, Fintype (Q l)]
    [∀ l, Nontrivial (Q l)]
    (a : ∀ s i, Q ⟨s,i⟩) (x : V → ∀ s i, Q ⟨s,i⟩) (W : T → V → ℝ) :
    (𝔼 b, 𝔼 z : (∀ l, Q l), ∑ v, W b v *
      ∏ s, L (a s) (fun i => z ⟨s,i⟩ + x v s i)) = 𝔼 b, ∑ v, W b v := by
  refine Finset.expect_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (stage_mean_sites (Z := fun s i => Q ⟨s,i⟩) a x (W b))
  exact Fintype.expect_equiv (slotEquiv Q) _ _ (fun _ => rfl)

end SarnakK.CellLaw
