module

public import SarnakK.RobustComparison

/-!
# Normalize the Gram matrix of a truncated square

For a feature expansion H(x,w) = Σ a(j,x) a(j,w), use
s(x) = 1 + H(x,x). The comparison kernel is H(x,w)² / (s(x)s(w)).
Weighted Cauchy–Schwarz controls its double integral without a
pointwise bound on the diagonal of H.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V J : Type} [Fintype J] (a : J → V → ℝ)

def diagWeight (x : V) : ℝ := 1 + ∑ j, a j x ^ 2

def normalized (j : J) (x : V) : ℝ := a j x / diagWeight a x

def comparison (x w : V) : ℝ := gram a x w * gram (normalized a) x w

theorem weight_ge (x : V) : 1 ≤ diagWeight a x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem gram_normalized (x w : V) :
    gram (normalized a) x w = gram a x w / (diagWeight a x * diagWeight a w) := by
  simp only [gram, normalized, div_mul_div_comm, Finset.sum_div]

theorem comparison_eq (x w : V) :
    comparison a x w = gram a x w ^ 2 / (diagWeight a x * diagWeight a w) := by
  rw [comparison, gram_normalized, ← mul_div_assoc, sq]

theorem gram_bounds (x w : V) :
    (0 ≤ comparison a x w ∧ comparison a x w ≤ 1) ∧ gram (normalized a) x w ≤ 1 := by
  have h1 : 1 ≤ diagWeight a x * diagWeight a w := by
    calc
      (1 : ℝ) = 1 * 1 := (one_mul _).symm
      _ ≤ _ := mul_le_mul (weight_ge a x) (weight_ge a w) zero_le_one
        (zero_le_one.trans (weight_ge a x))
  have hp := zero_lt_one.trans_le h1
  have hs : gram a x w ^ 2 ≤ diagWeight a x * diagWeight a w := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => a j x)
      (fun j => a j w)).trans ?_
    unfold diagWeight
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (zero_le_one.trans (weight_ge a x))
  rw [comparison_eq, gram_normalized]
  refine ⟨⟨div_nonneg (sq_nonneg _) hp.le, (div_le_one hp).mpr hs⟩, (div_le_one hp).mpr ?_⟩
  by_cases hx : gram a x w ≤ 1
  · exact hx.trans h1
  · have hx' := not_le.mp hx
    have hh := mul_le_mul_of_nonneg_left hx'.le (zero_lt_one.trans hx').le
    rw [mul_one, ← sq] at hh
    exact hh.trans hs

variable [Fintype V]

theorem comparison_density (m : ℝ) :
    (m * ∑ w, m * ∑ x, gram a x w) ^ 2 ≤
      (m * ∑ w, diagWeight a w) ^ 2 * (m * ∑ w, m * ∑ x, comparison a x w) := by
  let g (p : V × V) := Real.sqrt (diagWeight a p.2 * diagWeight a p.1)
  let f (p : V × V) := gram a p.2 p.1 / g p
  have hp (p : V × V) : 0 < diagWeight a p.2 * diagWeight a p.1 :=
    mul_pos (zero_lt_one.trans_le (weight_ge a _)) (zero_lt_one.trans_le (weight_ge a _))
  have hg (p : V × V) : g p ^ 2 = diagWeight a p.2 * diagWeight a p.1 :=
    Real.sq_sqrt (hp p).le
  have hf (p : V × V) : f p ^ 2 = comparison a p.2 p.1 := by
    rw [comparison_eq, show f p = gram a p.2 p.1 / g p from rfl, div_pow, hg]
  have hfg (p : V × V) : g p * f p = gram a p.2 p.1 :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp p)).ne'
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g f
  simp only [hfg, hg, hf, Fintype.sum_prod_type] at h
  have hprod : (∑ w, ∑ x, diagWeight a x * diagWeight a w) =
      (∑ x, diagWeight a x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hprod] at h
  simp only [← Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (m ^ 2)) using 1 <;> ring

/-- The path estimate now needs only a Gram representation, a scalar
mass condition and a bound on the error against restricted vectors.
The truncation and these bounds must be obtained for the given graph. -/
theorem paths_of_gram {m κ σ h δ : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h)
    (T : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (hmean : 0 < m * ∑ w, diagWeight a w)
    (hdense : (m * ∑ w, diagWeight a w) ^ 2 * (4 * κ + h) ≤
      (m * ∑ w, m * ∑ x, gram a x w) ^ 2)
    (herror : ∀ (f : V → ℝ) (S Z : Finset V),
      (m * ∑ w ∈ Z, m * ∑ x ∈ S, (gram a x w - squareKernel m T x w) * (f x * f w)) ≤
        δ * (m * ∑ x, f x ^ 2)) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) -
        2 * (δ * ∑ j, m * ∑ x, normalized a j x ^ 2))) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x := by
  have hl := le_of_mul_le_mul_left (hdense.trans (comparison_density a m)) (pow_pos hmean 2)
  exact paths_of_kernel hm hcap hκ hσ hh T hT hsym (comparison a)
    (fun x w => (gram_bounds a x w).1) hl
    (rectangle_of_features hm T (gram a) hT (normalized a)
      (fun x w => (gram_bounds a x w).2) herror)

end SarnakK.RobustSet
