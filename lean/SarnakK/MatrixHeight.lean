module

public import Mathlib

/-!
# Heights of the terminal determinant and adjugate

Each permutation contributes one product of entries. Replacing a
row by a coordinate vector does not increase the height bound H
when H is at least one. This gives a uniform estimate for every
cofactor, with the same constant as for the determinant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_bound (B : Matrix ι ι ℤ) {H : ℝ} (_hH : 1 ≤ H)
    (h : ∀ i j, |(B i j : ℝ)| ≤ H) :
    |(B.det : ℝ)| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
  have hsign (u : ℤˣ) : |(Int.castRingHom ℝ) (u : ℤ)| = 1 := by
    rcases Int.isUnit_eq_one_or u.isUnit with hu | hu
    · rw [hu, map_one, abs_one]
    · rw [hu, map_neg, map_one, abs_neg, abs_one]
  have heq : B.det = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i, B (σ i) i := by
    simpa using Matrix.det_apply' B
  change |(Int.castRingHom ℝ) B.det| ≤ _
  rw [heq, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, H ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [map_mul, abs_mul, hsign, one_mul, map_prod, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : ι, H := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => h (σ i) i)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm]

theorem adjugate_entry_bound (B : Matrix ι ι ℤ) {H : ℝ} (hH : 1 ≤ H)
    (h : ∀ i j, |(B i j : ℝ)| ≤ H) (i j : ι) :
    |(B.adjugate i j : ℝ)| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  refine det_bound _ hH ?_
  intro a b
  by_cases ha : a = j
  · subst a
    rw [Matrix.updateRow_self, Pi.single_apply]
    split <;> simp [hH, zero_le_one.trans hH]
  · rw [Matrix.updateRow_ne ha]
    exact h a b

theorem adjugate_row_bound (B : Matrix ι ι ℤ) {H : ℝ} (hH : 1 ≤ H)
    (h : ∀ i j, |(B i j : ℝ)| ≤ H) (i : ι) :
    (∑ j, |(B.adjugate i j : ℝ)|) ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  calc
    _ ≤ ∑ _j : ι, ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι :=
      Finset.sum_le_sum fun j _ => adjugate_entry_bound B hH h i j
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

end SarnakK.ColourMatrix
