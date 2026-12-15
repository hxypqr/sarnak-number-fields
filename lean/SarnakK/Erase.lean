module

public import SarnakK.Products

/-!
# Removing centered residue marks on a finite dictionary

Take independent uniform residues, with a different finite alphabet at
each prime. The dictionary word can be chosen after seeing every residue.
The exponential bound is uniform in this choice, including a maximizer.
-/

@[expose] public section
namespace SarnakK

open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

private lemma centered_product (a : ∀ i, Z i → ℝ) (ha : ∀ i, ∑ x, a i x = 0) (t : ℝ) :
    (∑ z : ∀ i, Z i, ∏ i, (1 + t * a i (z i))) = (Fintype.card (∀ i, Z i) : ℝ) := by
  calc
    _ = ∏ i, ∑ x : Z i, (1 + t * a i x) := (Fintype.prod_sum (fun i x => 1 + t * a i x)).symm
    _ = ∏ i, ∑ _x : Z i, (1 : ℝ) := by
      exact Finset.prod_congr rfl (fun i _ => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, mul_zero, add_zero])
    _ = ∑ _z : ∀ i, Z i, ∏ _i : I, (1 : ℝ) :=
      Fintype.prod_sum (κ := Z) (fun _ _ => (1 : ℝ))
    _ = _ := by simp

/-- Quantitative dictionary estimate. The row variables are normalized by
a common bound before applying this lemma. The right side tends to zero
after division by the number of primes if log(card J) = o(card I), by
first fixing the tolerance and finally sending it to zero. -/
theorem dictionary_erasure (a : J → ∀ i, Z i → ℝ)
    (hc : ∀ j i, ∑ x, a j i x = 0) (hb : ∀ j i x, |a j i x| ≤ 1)
    (pick : (∀ i, Z i) → J) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    (𝔼 z : ∀ i, Z i, |∑ i, a (pick z) i (z i)|) ≤
      ε * Fintype.card I + Fintype.card I * Real.exp (-(ε ^ 2 / 4) * Fintype.card I) *
        (2 * Fintype.card J) := by
  let t := ε / 2
  let d (j : J) (z : ∀ i, Z i) :=
    (∏ i, (1 + t * a j i (z i))) + ∏ i, (1 - t * a j i (z i))
  let C := (Fintype.card I : ℝ) * Real.exp (-(ε ^ 2 / 4) * Fintype.card I)
  have hC : 0 ≤ C := by unfold C; positivity
  have hsum (j : J) : (∑ z, d j z) = 2 * (Fintype.card (∀ i, Z i) : ℝ) := by
    unfold d
    simp only [sub_eq_add_neg, ← neg_mul]
    rw [Finset.sum_add_distrib, centered_product _ (hc j), centered_product _ (hc j), two_mul]
  have hpos (j : J) (z : ∀ i, Z i) : 0 ≤ d j z := by
    have h (i : I) : |t * a j i (z i)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (show 0 < t from half_pos he)]
      exact (mul_le_of_le_one_right (half_pos he).le (hb j i _)).trans (by linarith)
    exact add_nonneg (Finset.prod_nonneg (fun i _ => by linarith [(abs_le.mp (h i)).1]))
      (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (abs_le.mp (h i)).2))
  have hpoint (z : ∀ i, Z i) :
      |∑ i, a (pick z) i (z i)| ≤ ε * Fintype.card I + C * ∑ j, d j z := by
    have h := product_excess_bound Finset.univ (fun i => a (pick z) i (z i))
      (fun i _ => hb _ i _) ε he he'
    rw [Finset.card_univ] at h
    rw [add_comm, ← sub_le_iff_le_add]
    refine ((le_max_right _ _).trans h).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Finset.single_le_sum (f := fun j => d j z) (fun j _ => hpos j z)
      (Finset.mem_univ (pick z))
  by_cases hZ : Nonempty (∀ i, Z i)
  · have hcard : 0 < (Fintype.card (∀ i, Z i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpoint z)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    ring
  · have hz := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hZ)
    rw [Fintype.expect_eq_sum_div_card, hz, Nat.cast_zero, div_zero]
    positivity

/-- A centered divisibility mark on a single residue alphabet. -/
noncomputable def mark {Y : Type} [Fintype Y] (r x : Y) : ℝ :=
  (if x = r then (Fintype.card Y : ℝ) else 0) - 1

theorem mark_centered {Y : Type} [Fintype Y] (r : Y) : ∑ x, mark r x = 0 := by
  simp [mark, Finset.sum_sub_distrib]

theorem row_centered {Y A : Type} [Fintype Y] (B : Finset A) (r : A → Y) (b : A → ℝ) :
    (∑ x : Y, ∑ i ∈ B, mark (r i) x * b i) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, mark_centered, zero_mul, Finset.sum_const_zero]

end SarnakK
