module

public import SarnakK.RaisingBridgeClipping

/-!
# Charging the discarded part to marginal errors

A pair atom projects to a labelled row, including the public block.
The first moment of the overlap is summed over its other endpoint
before using Cauchy–Schwarz. This order of summation keeps the
estimate independent of the largest pair overlap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def rowLoad (proj : ι → κ) (w : ι → ℝ) (x : κ) : ℝ :=
  ∑ i, if proj i = x then w i else 0

theorem rowLoad_sum (proj : ι → κ) (w : ι → ℝ) (g : κ → ℝ) :
    ∑ i, w i * g (proj i) = ∑ x, rowLoad proj w x * g x := by
  simp only [rowLoad, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp [ite_mul]

private theorem clip_loss {x y : ℝ} (hy : 0 ≤ y) :
    (1 - retainFraction x y) ^ 2 * x ≤ |x-y| := by
  have hu := retain_bounds (x := x) hy
  have h : (1 - retainFraction x y) * x = x - min x y := by
    rw [sub_mul, one_mul, retain_mul hy]
  rw [sq, mul_assoc, h]
  have hl : x - min x y ≤ |x-y| := by
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left hxy, sub_self]; exact abs_nonneg _
    rw [min_eq_right hyx]; exact le_abs_self _
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (min_le_left x y))
    (sub_le_self _ hu.1)).trans hl

/-- The moment assumption allows zero row mass. In applications E is
the mass-weighted second moment of the sum of all neighboring overlaps. -/
def rowSecondMoment (proj : ι → κ) (w : ι → ℝ) (m p : κ → ℝ) (B : ℝ) : Prop :=
  ∃ E : κ → ℝ, (∀ x, 0 ≤ E x) ∧ (∑ x, E x) ≤ B ∧
    ∀ x, rowLoad proj w x ^ 2 ≤ m x * p x * E x

theorem actual_drop (proj : ι → κ) (w : ι → ℝ) (m p u : κ → ℝ) {B δ : ℝ}
    (hm : ∀ x, 0 ≤ m x) (hu : ∀ x, 0 ≤ u x)
    (hB : rowSecondMoment proj w m p B)
    (hδ : ∑ x, m x * |p x - u x| ≤ δ) :
    ∑ i, w i * (1 - retainFraction (p (proj i)) (u (proj i))) ≤ √(δ * B) := by
  obtain ⟨E,hE,hE',hs⟩ := hB
  let d (x : κ) := 1 - retainFraction (p x) (u x)
  have h₀ (x : κ) (_ : x ∈ (Finset.univ : Finset κ)) :=
    mul_nonneg (hm x) (abs_nonneg (p x - u x))
  have h₁ (x : κ) (_ : x ∈ (Finset.univ : Finset κ)) :
      (rowLoad proj w x * d x) ^ 2 ≤ m x * |p x - u x| * E x := by
    rw [mul_pow]
    calc
      _ ≤ (m x * p x * E x) * d x ^ 2 := mul_le_mul_of_nonneg_right (hs x) (sq_nonneg _)
      _ = m x * (d x ^ 2 * p x) * E x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (clip_loss (hu x)) (hm x)) (hE x)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => rowLoad proj w x * d x) h₀ (fun x _ => hE x) h₁
  have h := Real.sqrt_le_sqrt (hc.trans (mul_le_mul hδ hE'
    (Finset.sum_nonneg fun x _ => hE x) ((Finset.sum_nonneg h₀).trans hδ)))
  rw [Real.sqrt_sq_eq_abs] at h
  rw [rowLoad_sum proj w d]
  exact (le_abs_self _).trans h

theorem auxiliary_drop (proj : ι → κ) (w : ι → ℝ) (m p u : κ → ℝ) {C δ : ℝ}
    (hm : ∀ x, 0 ≤ m x) (hC : 0 ≤ C) (hrow : ∀ x, rowLoad proj w x ≤ C * m x)
    (hδ : ∑ x, m x * |p x - u x| ≤ δ) :
    ∑ i, w i * (u (proj i) - min (p (proj i)) (u (proj i))) ≤ C * δ := by
  rw [rowLoad_sum proj w (fun x => u x - min (p x) (u x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hd : u x - min (p x) (u x) ≤ |p x - u x| := by
    rcases le_total (p x) (u x) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    rw [min_eq_right h, sub_self]
    exact abs_nonneg _
  rw [← mul_assoc]
  exact mul_le_mul (hrow x) hd (sub_nonneg.mpr (min_le_right _ _)) (mul_nonneg hC (hm x))

end SarnakK.PrimeTransfer
