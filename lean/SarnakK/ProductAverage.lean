module

public import Mathlib

/-!
# Uniform averages over a product of finite residue spaces

Each coordinate may have a different cardinality. The formula also
includes the empty index set.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators

theorem expect_prod_coords {I : Type} [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)] (f : ∀ i, Z i → ℝ) :
    (𝔼 z : (∀ i, Z i), ∏ i, f i (z i)) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib,
    Fintype.card_pi, Nat.cast_prod]
  rw [Fintype.prod_sum f]

end SarnakK
