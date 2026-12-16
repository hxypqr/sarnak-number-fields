module

public import SarnakK.RaisingBridgeDeficit

/-!
# Product tests on a subset of primes

A nonnegative function with bounded reference mean is dominated by
a constant times a normalized density. This also covers a zero mean
since the reference law is strictly positive on every residue.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical

variable {X Y D : Type} [Fintype X] [Fintype Y]

theorem normalize_test (u g : Y → ℝ) (hu : ∀ y, 0 < u y) (h₁ : ∑ y, u y = 1)
    (hg : ∀ y, 0 ≤ g y) {U : ℝ} (hU : (∑ y, u y * g y) ≤ U) :
    ∃ a : Y → ℝ, (∀ y, 0 ≤ a y) ∧ ∑ y, u y * a y = 1 ∧ ∀ y, g y ≤ U * a y := by
  let m := ∑ y, u y * g y
  have hm : 0 ≤ m := Finset.sum_nonneg fun y _ => mul_nonneg (hu y).le (hg y)
  rcases (hm.trans hU).eq_or_lt with hz|h
  · refine ⟨fun _ => 1, fun _ => zero_le_one, by simpa using h₁,fun y => ?_⟩
    have he : u y * g y ≤ U := (Finset.single_le_sum (f := fun i => u i * g i)
      (fun i _ => mul_nonneg (hu i).le (hg i)) (Finset.mem_univ y)).trans hU
    rw [← hz,mul_one]
    exact nonpos_of_mul_nonpos_right (by simpa [← hz] using he) (hu y)
  let a (y : Y) := (g y + (U - m)) / U
  refine ⟨a,fun y => div_nonneg (add_nonneg (hg y) (sub_nonneg.mpr hU)) h.le,?_,?_⟩
  · unfold a
    simp only [← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,h₁,one_mul]
    change (m + (U - m)) / U = 1
    rw [add_sub_cancel,div_self h.ne']
  · intro y
    unfold a
    rw [mul_div_cancel₀ _ h.ne']
    exact le_add_of_nonneg_right (sub_nonneg.mpr hU)

variable [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]

theorem ProductDensity.subset {p : X → ℝ} {b : ∀ d, X → R d} {u : ∀ d, R d → ℝ}
    {C : ℝ} (hd : ProductDensity p b u C) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ i y, 0 < u i y) (h₁ : ∀ i, ∑ y, u i y = 1)
    (s : Finset D) (g : ∀ i, R i → ℝ) (U : D → ℝ)
    (hg : ∀ i y, 0 ≤ g i y) (hU : ∀ i, ∑ y, u i y * g i y ≤ U i) :
    (∑ x, p x * ∏ i ∈ s, g i (b i x)) ≤ C * ∏ i ∈ s, U i := by
  choose a ha ha₁ hle using fun i => normalize_test (u i) (g i) (hu i) (h₁ i) (hg i) (hU i)
  let f (i : D) (v : R i) := if i ∈ s then a i v else 1
  have hf (i : D) (v : R i) : 0 ≤ f i v := by
    unfold f
    split
    · exact ha i v
    · exact zero_le_one
  have hf₁ (i : D) : ∑ y, u i y * f i y = 1 := by
    by_cases hi : i ∈ s <;> simp [f,hi,ha₁,h₁]
  have hs (x : X) : (∏ i ∈ s, f i (b i x)) = ∏ i, f i (b i x) :=
    Finset.prod_subset (Finset.subset_univ s) fun i _ hi => ite_eq_right hi
  have hUn (i : D) : 0 ≤ U i :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hu i y).le (hg i y)).trans (hU i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd f hf hf₁)
    (Finset.prod_nonneg fun i _ => hUn i))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_assoc,← hs, mul_comm (∏ i ∈ s, f i (b i x)),← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hg i _) ?_) (hp x)
  exact fun i hi => by simpa [f,hi] using hle i (b i x)

end SarnakK.PrimeTransfer
