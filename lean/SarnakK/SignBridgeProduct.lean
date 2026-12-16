module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# A single net serves all product tests on aligned boxes

The pointwise product of two dictionary entries stays in the unit
ball. The product dictionary has squared cardinality and twice the
mesh. Entries are chosen separately at each start.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw

variable {V J : Type} {S : Set (V → ℝ)} {D : J → V → ℂ} {η : ℝ}

structure WordNet (S : Set (V → ℝ)) (D : J → V → ℂ) (η : ℝ) : Prop where
  bounded : ∀ j x, ‖D j x‖ ≤ 1
  cover : ∀ F ∈ S, ∃ j, ∀ x, ‖(F x : ℂ) - D j x‖ ≤ η

def productWords (D : J → V → ℂ) (j : J × J) (x : V) : ℂ := D j.1 x * D j.2 x

theorem WordNet.product_bounded (h : WordNet S D η) (j : J × J) (x : V) :
    ‖productWords D j x‖ ≤ 1 := by
  rw [productWords,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.bounded j.2 x)).trans (h.bounded j.1 x)

theorem WordNet.product (h : WordNet S D η) {F G : V → ℝ} (hf : F ∈ S) (hg : G ∈ S)
    (hG : ∀ x, |G x| ≤ 1) :
    ∃ j, ∀ x, ‖((F x * G x : ℝ) : ℂ) - productWords D j x‖ ≤ 2 * η := by
  obtain ⟨i,hi⟩ := h.cover F hf
  obtain ⟨j,hj⟩ := h.cover G hg
  refine ⟨(i,j),fun x => ?_⟩
  rw [Complex.ofReal_mul]
  have he : (F x : ℂ) * G x - productWords D (i,j) x =
      ((F x : ℂ) - D i x) * G x + D i x * ((G x : ℂ) - D j x) := by
    simp only [productWords]
    ring
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hG x)).trans (hi x)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.bounded i x)).trans (hj x)

theorem product_card [Fintype J] {P : ℝ} {k : ℕ} (h : (Fintype.card J : ℝ) ≤ P^k) :
    (Fintype.card (J × J) : ℝ) ≤ P^(k+k) := by
  rw [Fintype.card_prod,Nat.cast_mul,pow_add]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) h

end SarnakK.OrdinaryLaw
