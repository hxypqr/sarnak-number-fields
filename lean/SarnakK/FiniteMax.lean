module

public import Mathlib

/-!
# A finite maximum from two exponential moment bounds

The selected index may depend on the sample. Each exponential moment
hypothesis is used only for a fixed index.
-/

@[expose] public section

namespace SarnakK
open scoped BigOperators

/-- A two-sided moment bound allows an arbitrary sample-dependent choice.
The logarithmic cost counts the two signs for each index. -/
theorem finite_max_mgf {X J : Type} [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
    (f : J → X → ℝ) (pick : X → J) {t B : ℝ} (ht : 0 < t)
    (hp : ∀ j, (𝔼 x, Real.exp (t * f j x)) ≤ Real.exp B)
    (hm : ∀ j, (𝔼 x, Real.exp (-t * f j x)) ≤ Real.exp B) :
    (𝔼 x, |f (pick x) x|) ≤ (Real.log (2 * Fintype.card J) + B) / t := by
  let g (x : X) := t * |f (pick x) x|
  let F (j : J) (x : X) := Real.exp (t * f j x) + Real.exp (-t * f j x)
  let L := Real.log (2 * Fintype.card J) + B
  have hsite (x : X) : Real.exp (g x) ≤ ∑ j, F j x := by
    have hnonneg (j : J) : 0 ≤ F j x :=
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    refine le_trans (b := F (pick x) x) ?_
      (Finset.single_le_sum (f := fun j => F j x) (fun j _ => hnonneg j)
        (Finset.mem_univ (pick x)))
    unfold g F
    rcases le_total 0 (f (pick x) x) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hfixed (j : J) : (𝔼 x, F j x) ≤ Real.exp B + Real.exp B := by
    unfold F
    rw [Finset.expect_add_distrib]
    exact add_le_add (hp j) (hm j)
  have hmean : (𝔼 x, Real.exp (g x)) ≤ Real.exp L := by
    refine (Finset.expect_le_expect (s := Finset.univ) (fun x _ => hsite x)).trans ?_
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (fun j _ => hfixed j)).trans ?_
    have hc : 0 < (Fintype.card J : ℝ) := by positivity
    unfold L
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add,
      Real.exp_log (by positivity)]
    exact le_of_eq (by push_cast; ring)
  have hcenter : (𝔼 x, (g x - L + 1)) ≤ 1 := by
    refine (Finset.expect_le_expect (s := Finset.univ)
      (fun x _ => Real.add_one_le_exp (g x - L))).trans ?_
    simp only [Real.exp_sub, div_eq_mul_inv, ← Finset.expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos L)).mpr hmean
  simp only [g, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect] at hcenter
  rw [le_div_iff₀ ht]
  change (𝔼 x, |f (pick x) x|) * t ≤ L
  linarith only [hcenter]

end SarnakK
