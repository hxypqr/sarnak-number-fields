module

public import SarnakK.IdealPair

/-!
# Counting sites of a translated row

For a fixed row the representative is chosen once in each residue
class. A current site is determined by its class and the index of the
corresponding old site. Thus each old index occurs at most as many
times as the norm of the principal row ideal. There is one further
norm factor coming from the hit in the row weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped NumberField BigOperators Classical

variable {K V J : Type} [Field K] [NumberField K]

structure RowCover (P : Ideal (𝓞 K)) (a : 𝓞 K) (v : V → 𝓞 K) (u : J → 𝓞 K) where
  nonzero : a ≠ 0
  generated : Ideal.span {a} = P
  rep : (𝓞 K ⧸ P) → 𝓞 K
  residue : ∀ b, Ideal.Quotient.mk P (rep b) = b
  index : V → J
  cover : ∀ x, v x = rep (Ideal.Quotient.mk P (v x)) + a * u (index x)

variable {P : Ideal (𝓞 K)} {a : 𝓞 K} {v : V → 𝓞 K} {u : J → 𝓞 K}
    (C : RowCover P a v u)

include C in
omit [NumberField K] in
theorem RowCover.ne : P ≠ ⊥ :=
  C.generated ▸ mt Ideal.span_singleton_eq_bot.mp C.nonzero

omit [NumberField K] in
theorem RowCover.embed (hv : Function.Injective v) :
    Function.Injective (fun x => (Ideal.Quotient.mk P (v x),C.index x)) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply hv
  exact (C.cover x).trans ((congrArg₂ (· + ·) (congrArg C.rep h₁)
    (congrArg (fun i => a * u i) h₂)).trans (C.cover y).symm)

variable [Fintype V] [Fintype J] [Nonempty J] [Fintype (𝓞 K ⧸ P)]

omit [Nonempty J] in
theorem RowCover.sum_bound (hv : Function.Injective v) (G : J → ℝ) (hg : ∀ i, 0 ≤ G i) :
    (∑ x, G (C.index x)) ≤ (Ideal.absNorm P : ℝ) * ∑ j, G j := by
  let f := fun x => (Ideal.Quotient.mk P (v x),C.index x)
  calc
    _ = ∑ t ∈ Finset.univ.image f, G t.2 :=
      (Finset.sum_image (f := fun t : (𝓞 K ⧸ P) × J => G t.2) (C.embed hv).injOn).symm
    _ ≤ ∑ t : (𝓞 K ⧸ P) × J, G t.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hg _)
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ideal_quotient_card]

theorem RowCover.mean_bound (hv : Function.Injective v) (F : V → ℝ) (G : J → ℝ)
    (hg : ∀ i, 0 ≤ G i) (h : ∀ x, F x ≤ (Ideal.absNorm P : ℝ) * G (C.index x)) :
    (𝔼 x, F x) ≤
      ((Ideal.absNorm P : ℝ)^2 * Fintype.card J / Fintype.card V) * 𝔼 i, G i := by
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  calc
    _ ≤ ((Ideal.absNorm P : ℝ) * ∑ x, G (C.index x)) / Fintype.card V := by
      rw [Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
    _ ≤ ((Ideal.absNorm P : ℝ) * ((Ideal.absNorm P : ℝ) * ∑ i, G i)) / Fintype.card V :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (C.sum_bound hv G hg)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [div_mul_eq_mul_div,mul_assoc (_ ^ 2),mul_div_cancel₀ _ hj]
      ring

end SarnakK.CellLaw
