module

public import SarnakK.SeedBand

/-!
# A finite grid with explicit polynomial cardinality

The mesh parameter is an integer. The number of colours is bounded by
a fixed polynomial in that parameter, independently of the prime scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open scoped Classical

abbrev Colours (d C L : ℕ) := Fin d → Fin (C * L + 1)

theorem card (d C L : ℕ) : Fintype.card (Colours d C L) = (C*L+1)^d := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

private def digit (R S L : ℕ) (x : ℝ) : Fin (2*R*S*L+1) :=
  ⟨min ⌊(x + R) * (S : ℝ) * L⌋₊ (2*R*S*L),Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem digit_val {R : ℕ} (S L : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    (digit R S L x).val = ⌊(x + R) * (S : ℝ) * L⌋₊ := by
  apply min_eq_left
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp hx).2]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem digit_close {R S L : ℕ} (hs : 0 < S) (hl : 0 < L) {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) (he : digit R S L x = digit R S L y) :
    |x-y| ≤ 1 / ((S : ℝ) * L) := by
  have hf := congrArg Fin.val he
  rw [digit_val _ _ hx,digit_val _ _ hy] at hf
  have hx₁ := Nat.lt_floor_add_one ((x + R) * (S : ℝ) * L)
  have hy₁ := Nat.lt_floor_add_one ((y + R) * (S : ℝ) * L)
  have hx₂ := Nat.floor_le (show 0 ≤ (x + R) * (S : ℝ) * L from
    mul_nonneg (mul_nonneg (by linarith [(abs_le.mp hx).1]) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
  have hy₂ := Nat.floor_le (show 0 ≤ (y + R) * (S : ℝ) * L from
    mul_nonneg (mul_nonneg (by linarith [(abs_le.mp hy).1]) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
  rw [hf] at hx₁ hx₂
  rw [abs_sub_le_iff]
  constructor <;> rw [le_div_iff₀ (by positivity)] <;> linarith only [hx₁,hx₂,hy₁,hy₂]

theorem grid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℕ, ∀ L : ℕ, 0 < L → ∃ f : E → Colours (Module.finrank ℝ E) C L,
      ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → f x = f y → dist x y ≤ 1 / (L : ℝ) := by
  let φ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let F := φ.toContinuousLinearMap
  let G := φ.symm.toContinuousLinearMap
  obtain ⟨R,hR⟩ := exists_nat_gt (‖F‖ * 2)
  obtain ⟨S,hS⟩ := exists_nat_gt ‖G‖
  have hs : 0 < S := Nat.cast_pos.mp ((norm_nonneg G).trans_lt hS)
  have hb (x : E) (hx : ‖x‖ ≤ 2) (i) : |F x i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((F.le_opNorm x).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hR.le))
  refine ⟨2*R*S,fun L hL => ⟨fun x i => digit R S L (F x i),?_⟩⟩
  intro x y hx hy h
  have h₁ : ‖F x - F y‖ ≤ 1 / ((S : ℝ) * L) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact digit_close hs hL (hb x hx i) (hb y hy i) (congrFun h i)
  calc
    _ = ‖G (F x - F y)‖ := by
      rw [dist_eq_norm,map_sub]
      simp only [G,F,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖G‖ * ‖F x - F y‖ := G.le_opNorm _
    _ ≤ (S : ℝ) * (1 / ((S : ℝ) * L)) := mul_le_mul hS.le h₁ (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by field_simp

end SarnakK.OrdinaryLaw.EntropyGrid
