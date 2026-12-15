module

public import Mathlib

/-!
# Resampling one coordinate of a finite product

The old coordinate and an independent fresh value exchange places by an
involution of the product with one extra copy of the coordinate space.
-/

@[expose] public section
noncomputable section

namespace SarnakK

open scoped BigOperators Classical

theorem expect_resample {I : Type} [Fintype I] [DecidableEq I] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] (f : (∀ i, Z i) → ℝ) (i : I) :
    (𝔼 z : (∀ i, Z i), 𝔼 x : Z i, f (Function.update z i x)) = 𝔼 z, f z := by
  let swap (p : (∀ j, Z j) × Z i) : (∀ j, Z j) × Z i :=
    (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive swap := by
    rintro ⟨z, x⟩
    simp only [swap, Function.update_idem, Function.update_self, Function.update_eq_self]
  let e : Equiv.Perm ((∀ j, Z j) × Z i) := ⟨swap, swap, h, h⟩
  calc
    _ = 𝔼 p : (∀ j, Z j) × Z i, f (Function.update p.1 i p.2) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 p : (∀ j, Z j) × Z i, f p.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]

end SarnakK
