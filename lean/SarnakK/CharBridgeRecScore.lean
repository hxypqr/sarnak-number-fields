module

public import SarnakK.CharBridgeRecOrigins

/-! # Projecting sparse cubes to a dense set of directions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {G : Type} [AddCommGroup G] {B E : Finset G} {j : ℕ}

def directions (B E : Finset G) (j : ℕ) : Finset (Fin j → ↥B) :=
  Finset.univ.filter fun y => Contains E (fun i => (y i).val)

theorem census_sq (hd : ∀ x ∈ E, ∀ y ∈ E, y-x ∈ B) (j : ℕ) :
    census B E j ^ 2 ≤ (directions B E j).card * census B E (j+1) := by
  let f := fun y : Fin j → ↥B => ((origins E (fun i => (y i).val)).card:ℝ)
  have he : census B E j = ∑ y ∈ directions B E j, f y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hn : ¬ (origins E (fun i => (y i).val)).Nonempty := by
      rw [origins_nonempty]
      exact fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [f,Finset.not_nonempty_iff_eq_empty.mp hn]
  rw [he,census_succ hd]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

def score (B E : Finset G) (l : ℝ) (j : ℕ) : ℝ :=
  l^(2^j) * census B E j / (B.card:ℝ)^(j+1)

theorem score_nonneg (B E : Finset G) {l : ℝ} (hl : 0 ≤ l) (j : ℕ) : 0 ≤ score B E l j :=
  div_nonneg (mul_nonneg (pow_nonneg hl _) (census_nonneg _ _ _)) (by positivity)

theorem score_step (hb : B.Nonempty) (hd : ∀ x ∈ E, ∀ y ∈ E, y-x ∈ B)
    (l : ℝ) (j : ℕ) :
    score B E l j ^ 2 * (B.card:ℝ)^j ≤
      (directions B E j).card * score B E l (j+1) := by
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  unfold score
  rw [pow_succ 2 j,pow_mul]
  calc
    _ = (l^(2^j))^2 * census B E j ^ 2 / (B.card:ℝ)^(j+1+1) := by
      rw [pow_succ (B.card:ℝ) (j+1),pow_succ (B.card:ℝ) j]
      field_simp
    _ ≤ (l^(2^j))^2 * ((directions B E j).card * census B E (j+1)) /
        (B.card:ℝ)^(j+1+1) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (census_sq hd j)
        (sq_nonneg _)) (by positivity)
    _ = _ := by ring

theorem score_lower (hb : B.Nonempty) (hd : ∀ x ∈ E, ∀ y ∈ E, y-x ∈ B)
    {l : ℝ} (hl : 0 ≤ l) {S : ℕ} (hs : (B.card:ℝ) ≤ S * (l * E.card)) (j : ℕ) :
    1 ≤ (S:ℝ)^(2^j) * score B E l j := by
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  induction j with
  | zero =>
    rw [score,census_zero,pow_zero,pow_one,pow_one,zero_add,pow_one,← mul_div_assoc]
    exact (one_le_div hp).mpr hs
  | succ j ih =>
    have hc : ((directions B E j).card:ℝ) ≤ (B.card:ℝ)^j := by
      have hn := Finset.card_le_univ (directions B E j)
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hn
      exact_mod_cast hn
    have hstep : score B E l j ^ 2 ≤ score B E l (j+1) := by
      apply le_of_mul_le_mul_right _ (pow_pos hp j)
      rw [mul_comm (score B E l (j+1))]
      exact (score_step hb hd l j).trans (mul_le_mul_of_nonneg_right hc (score_nonneg _ _ hl _))
    rw [pow_succ 2 j,pow_mul]
    have he := one_le_pow₀ ih (n := 2)
    rw [mul_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_left hstep (sq_nonneg _))

theorem many_directions (hb : B.Nonempty) (hd : ∀ x ∈ E, ∀ y ∈ E, y-x ∈ B)
    {l : ℝ} (hl : 0 ≤ l) {S C : ℕ} (hs : (B.card:ℝ) ≤ S * (l * E.card))
    (hc : score B E l (j+1) ≤ C) :
    Many B j (S^(2^(j+1)) * C) (Contains E) := by
  have he := one_le_pow₀ (score_lower hb hd hl hs j) (n := 2)
  rw [mul_pow,← pow_mul,← pow_succ] at he
  have h : (B.card:ℝ)^j ≤ (S:ℝ)^(2^(j+1)) * C * (directions B E j).card := by
    calc
      _ ≤ ((S:ℝ)^(2^(j+1)) * score B E l j ^ 2) * (B.card:ℝ)^j :=
        le_mul_of_one_le_left (by positivity) he
      _ ≤ (S:ℝ)^(2^(j+1)) * ((directions B E j).card * (C:ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((score_step hb hd l j).trans
          (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  change B.card^j ≤ S^(2^(j+1)) * C * (directions B E j).card
  exact_mod_cast h

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport