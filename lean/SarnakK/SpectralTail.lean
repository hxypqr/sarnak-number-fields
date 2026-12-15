module

public import SarnakK.RobustGram

/-!
# Removing the rectangle hypothesis in the robust path estimate

A discarded mode has a nonnegative squared eigenvalue at most δ.
A Bessel bound on the discarded modes gives a bilinear error bound.
Restriction to a rectangle uses two different restrictions of the
same vector. No pointwise control on the error kernel is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V J I : Type} [Fintype V] [Fintype J] [Fintype I]

theorem rectangle_error {m δ : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ δ) (B : V → V → ℝ)
    (hop : ∀ f g : V → ℝ, (m * ∑ w, m * ∑ x, B x w * (f x * g w)) ≤
      δ / 2 * ((m * ∑ x, f x ^ 2) + (m * ∑ w, g w ^ 2)))
    (f : V → ℝ) (S Z : Finset V) :
    (m * ∑ w ∈ Z, m * ∑ x ∈ S, B x w * (f x * f w)) ≤ δ * (m * ∑ x, f x ^ 2) := by
  let r (A : Finset V) (x : V) := if x ∈ A then f x else 0
  have hr (A : Finset V) : (m * ∑ x, r A x ^ 2) ≤ m * ∑ x, f x ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
    unfold r
    split
    · exact le_rfl
    · simpa using sq_nonneg (f x)
  have he (w : V) : (m * ∑ x, B x w * (r S x * r Z w)) =
      if w ∈ Z then m * ∑ x ∈ S, B x w * (f x * f w) else 0 := by
    by_cases hw : w ∈ Z
    · simp [r, hw, ite_mul, mul_ite]
    · simp [r, hw]
  have ha := hop (r S) (r Z)
  simp [he] at ha
  refine ha.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add (hr S) (hr Z)) (show 0 ≤ δ / 2 by positivity)
  exact h.trans_eq (by ring)

def projection (m : ℝ) (u : I → V → ℝ) (f : V → ℝ) (i : I) : ℝ :=
  m * ∑ x, u i x * f x

theorem tail_pairing (m : ℝ) (u : I → V → ℝ) (c : I → ℝ) (f g : V → ℝ) :
    (m * ∑ w, m * ∑ x, (-(∑ i, c i * (u i x * u i w))) * (f x * g w)) =
      ∑ i, -(c i * (projection m u f i * projection m u g i)) := by
  have he (x w : V) :
      (-(∑ i, c i * (u i x * u i w))) * (f x * g w) =
        ∑ i, -(c i * ((u i x * f x) * (u i w * g w))) := by
    rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
  simp only [he, Finset.mul_sum]
  have swap (w : V) :
      (∑ x, ∑ i, m * (m * -(c i * ((u i x * f x) * (u i w * g w))))) =
        ∑ i, ∑ x, m * (m * -(c i * ((u i x * f x) * (u i w * g w)))) :=
    Finset.sum_comm
  simp only [swap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold projection
  simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem tail_energy {m δ : ℝ} (hd : 0 ≤ δ)
    (u : I → V → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ δ)
    (hb : ∀ f : V → ℝ, (∑ i, projection m u f i ^ 2) ≤ m * ∑ x, f x ^ 2)
    (f g : V → ℝ) :
    (m * ∑ w, m * ∑ x, (-(∑ i, c i * (u i x * u i w))) * (f x * g w)) ≤
      δ / 2 * ((m * ∑ x, f x ^ 2) + (m * ∑ w, g w ^ 2)) := by
  rw [tail_pairing]
  calc
    _ ≤ ∑ i, δ / 2 * (projection m u f i ^ 2 + projection m u g i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let x := projection m u f i
      let y := projection m u g i
      have h₁ := mul_nonneg (hc i).1 (sq_nonneg (x + y))
      have h₂ := mul_nonneg (sub_nonneg.mpr (hc i).2) (add_nonneg (sq_nonneg x) (sq_nonneg y))
      change -(c i * (x * y)) ≤ δ / 2 * (x ^ 2 + y ^ 2)
      linarith only [h₁, h₂]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb f) (hb g)) (by positivity)

/-- Uniform trace bound for normalized features. At a vertex with
diagonal t the total squared size equals t/(1+t)², at most 1/4. -/
theorem normalized_trace (a : J → V → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hcap : m * Fintype.card V ≤ 1) :
    (∑ j, m * ∑ x, normalized a j x ^ 2) ≤ 1 / 4 := by
  have h (x : V) : (∑ j, normalized a j x ^ 2) ≤ 1 / 4 := by
    simp only [normalized, div_pow, ← Finset.sum_div]
    rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le (weight_ge a x)) 2)]
    unfold diagWeight
    linarith only [sq_nonneg ((∑ j, a j x ^ 2) - 1)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => h x) hm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by norm_num) hcap

theorem paths_of_tail (a : J → V → ℝ) {m κ σ h δ : ℝ}
    (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (T : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (hmean : 0 < m * ∑ w, diagWeight a w)
    (hdense : (m * ∑ w, diagWeight a w) ^ 2 * (4 * κ + h) ≤
      (m * ∑ w, m * ∑ x, gram a x w) ^ 2)
    (u : I → V → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ δ)
    (hb : ∀ f : V → ℝ, (∑ i, projection m u f i ^ 2) ≤ m * ∑ x, f x ^ 2)
    (hdec : ∀ x w, gram a x w - squareKernel m T x w = -(∑ i, c i * (u i x * u i w))) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - δ / 2)) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x := by
  have hop := rectangle_error hm hd (fun x w => -(∑ i, c i * (u i x * u i w)))
    (tail_energy hd u c hc hb)
  obtain ⟨A,hA,ha⟩ := paths_of_gram a (δ := δ) hm hcap hκ hσ hh T hT hsym hmean hdense
    (by simp only [hdec]; exact hop)
  refine ⟨A,hA,?_⟩
  intro S hs S' hs' hS hS'
  refine le_trans ?_ (ha S hs S' hs' hS hS')
  refine pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub le_rfl ?_)) 2
  linarith only [mul_le_mul_of_nonneg_left (normalized_trace a hm hcap) hd]

end SarnakK.RobustSet
