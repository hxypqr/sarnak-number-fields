module

public import Mathlib

/-!
# Weighted variation on a retained set of residue pairs

For a joint distribution p and the product q of its marginals, the
absolute continuity condition holds even when some marginals vanish.
Set L to zero outside the retained set. The KL sum is still taken over
the whole label space. This distinction keeps the two masses equal.
-/

@[expose] public section

namespace SarnakK
open Real

/-- The pointwise square-root estimate includes atoms of zero p-mass. -/
lemma hellinger_atom_le_kl {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hac : 0 < x → 0 < y) :
    (√x - √y) ^ 2 ≤ x * log (x / y) - x + y := by
  rcases hx.eq_or_lt with he | hx'
  · subst x
    simp [sq_sqrt hy]
  have hy' := hac hx'
  have h := log_le_sub_one_of_pos (show 0 < √y / √x by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hy, log_sqrt hx] at h
  have h' := mul_le_mul_of_nonneg_left h hx
  have hxy : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    rw [show √x * √y * √x = (√x) ^ 2 * √y by ring, sq_sqrt hx]
  rw [mul_sub x (√y / √x), hxy] at h'
  rw [log_div hx'.ne' hy'.ne']
  linarith only [h', sq_sqrt hx, sq_sqrt hy]

variable {ι : Type*}

/-- Unnormalized finite measures of equal mass suffice. -/
theorem hellinger_le_kl (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hm : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    ∑ i ∈ s, (√(p i) - √(q i)) ^ 2 ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  have h := Finset.sum_le_sum (s := s) (fun i hi =>
    hellinger_atom_le_kl (hp i hi) (hq i hi) (hac i hi))
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hm, sub_add_cancel] at h

private lemma weighted_variation_atom {x y l A : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l) (hla : l ≤ A) :
    (l * |x - y|) ^ 2 ≤ l * (x + y) * (2 * A * (√x - √y) ^ 2) := by
  have h : (√x + √y) ^ 2 ≤ 2 * (x + y) := by
    linarith only [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - √y)]
  have hxy : x - y = (√x + √y) * (√x - √y) := by
    rw [← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]
  calc
    _ = (l ^ 2 * (√x + √y) ^ 2) * (√x - √y) ^ 2 := by
      rw [mul_pow, sq_abs, hxy, mul_pow, mul_assoc]
    _ ≤ (l * A * (2 * (x + y))) * (√x - √y) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_left hla hl) h
        (sq_nonneg _) (mul_nonneg hl (hl.trans hla))
    _ = _ := by ring

/-- Cauchy–Schwarz with the actual overlap mass in the first factor
and the uniform bound A on overlaps in the second factor. -/
theorem weighted_variation_sq_le_kl (s : Finset ι) (p q L : ι → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hm : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (hL : ∀ i ∈ s, 0 ≤ L i) (hLA : ∀ i ∈ s, L i ≤ A) :
    (∑ i ∈ s, L i * |p i - q i|) ^ 2 ≤
      (∑ i ∈ s, L i * (p i + q i)) * (2 * A * ∑ i ∈ s, p i * log (p i / q i)) := by
  have hf (i : ι) (hi : i ∈ s) : 0 ≤ L i * (p i + q i) :=
    mul_nonneg (hL i hi) (add_nonneg (hp i hi) (hq i hi))
  have hg (i : ι) (_hi : i ∈ s) : 0 ≤ 2 * A * (√(p i) - √(q i)) ^ 2 := by positivity
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => L i * |p i - q i|) hf hg (fun i hi =>
      weighted_variation_atom (hp i hi) (hq i hi) (hL i hi) (hLA i hi))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hf)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hellinger_le_kl s p q hp hq hac hm) (by positivity)

/-- For two labels the comparison law is the product of their marginals.
The last sum is the mutual information for the given joint law. -/
theorem weighted_variation_le_mutual_information {α β : Type*}
    [Fintype α] [Fintype β] (p q L : α × β → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hp : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (hq : ∀ x y, q (x, y) = (∑ b, p (x, b)) * ∑ a, p (a, y))
    (hL : ∀ z, 0 ≤ L z) (hLA : ∀ z, L z ≤ A) :
    ∑ z, L z * |p z - q z| ≤
      √(∑ z, L z * (p z + q z)) * √(2 * A * ∑ z, p z * log (p z / q z)) := by
  have hq0 (z : α × β) : 0 ≤ q z := by
    obtain ⟨x, y⟩ := z
    rw [hq]
    exact mul_nonneg (Finset.sum_nonneg fun b _ => hp (x, b))
      (Finset.sum_nonneg fun a _ => hp (a, y))
  have hac (z : α × β) : 0 < p z → 0 < q z := by
    obtain ⟨x, y⟩ := z
    intro h
    rw [hq]
    exact mul_pos
      (h.trans_le (Finset.single_le_sum (f := fun b => p (x, b))
        (fun b _ => hp (x, b)) (Finset.mem_univ y)))
      (h.trans_le (Finset.single_le_sum (f := fun a => p (a, y))
        (fun a _ => hp (a, y)) (Finset.mem_univ x)))
  have hmass : ∑ z, p z = ∑ z, q z := by
    have hr := hm
    have hc := hm
    rw [Fintype.sum_prod_type] at hr
    rw [Fintype.sum_prod_type_right] at hc
    rw [hm, Fintype.sum_prod_type]
    simp only [hq, ← Finset.mul_sum, hc, mul_one, hr]
  have hfirst : 0 ≤ ∑ z, L z * (p z + q z) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hL z) (add_nonneg (hp z) (hq0 z))
  have h := sqrt_le_sqrt (weighted_variation_sq_le_kl Finset.univ p q L hA
    (fun i _ => hp i) (fun i _ => hq0 i) (fun i _ => hac i) hmass
    (fun i _ => hL i) (fun i _ => hLA i))
  have hn : 0 ≤ ∑ z, L z * |p z - q z| :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hL z) (abs_nonneg _)
  rwa [sqrt_sq hn, sqrt_mul hfirst] at h

end SarnakK
