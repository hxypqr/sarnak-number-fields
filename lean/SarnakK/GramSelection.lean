module

public import Mathlib

/-!
# Weighted Gram selection for the two lower levels

The four families are indexed by a level and a choice of `j = k` or
`j = k - ℓ`. A vector in a test set is the unscaled product of the centered
density with a cost-one test. All bounds concern the inner product at the
given level, which may include the weight W. No maximizing test is required.
-/

@[expose] public section

namespace SarnakK
open scoped Classical

variable {ι : Type*}

section Gram
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma gram_pair_bound {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ‖inner ℂ x y‖ ≤ δ) (p q : ℂ) :
    ‖inner ℂ (((a : ℂ) * p) • x) (((b : ℂ) * q) • y)‖ ≤
      δ / 2 * ((a * ‖p‖ ^ 2) * b + a * (b * ‖q‖ ^ 2)) := by
  rw [inner_smul_left, inner_smul_right]
  simp only [norm_mul, RCLike.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    _ ≤ (a * ‖p‖) * ((b * ‖q‖) * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by positivity))
        (by positivity)
    _ ≤ δ / 2 * ((a * ‖p‖ ^ 2) * b + a * (b * ‖q‖ ^ 2)) := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg hδ ha) hb)
        (sq_nonneg (‖p‖ - ‖q‖))
      linarith only [h]

/-- The diagonal is bounded after weighting by V. Off the diagonal one
needs a bound on the inner products of the *unscaled* vectors. -/
theorem weighted_gram_bessel (s : Finset ι) (V : ι → ℝ) (v : ι → E) (f : E)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hV : ∀ i ∈ s, 0 ≤ V i)
    (hd : ∀ i ∈ s, V i * ‖v i‖ ^ 2 ≤ C)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ δ) :
    ∑ i ∈ s, V i * ‖inner ℂ (v i) f‖ ^ 2 ≤ (C + δ * ∑ i ∈ s, V i) * ‖f‖ ^ 2 := by
  let b (i : ι) := inner ℂ (v i) f
  let d (i : ι) := V i * ‖b i‖ ^ 2
  let u (i : ι) := ((V i : ℂ) * b i) • v i
  let A := ∑ i ∈ s, d i
  let M := ∑ i ∈ s, V i
  have hd0 (i : ι) (hi : i ∈ s) : 0 ≤ d i := mul_nonneg (hV i hi) (sq_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg hd0
  have hM : 0 ≤ M := Finset.sum_nonneg hV
  have hu : inner ℂ (∑ i ∈ s, u i) f = (A : ℂ) := by
    unfold A
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u d
    rw [inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.ofReal_mul, Complex.ofReal_pow]
    exact congrArg (fun z : ℂ => (V i : ℂ) * z) (Complex.conj_mul' (b i))
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖inner ℂ (u i) (u j)‖ ≤ (if j = i then C * d i else 0) +
        δ / 2 * (d i * V j + V i * d j) := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hi0 := hV i hi
      have hdi := hd0 i hi
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (norm_inner_le_norm _ _).trans ?_
      rw [← sq]
      calc
        ‖u i‖ ^ 2 = (V i * ‖v i‖ ^ 2) * d i := by
          unfold u d
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hi0]
          ring
        _ ≤ C * d i := mul_le_mul_of_nonneg_right (hd i hi) hdi
    · rw [ite_eq_right (Ne.symm hij), zero_add]
      exact gram_pair_bound (hV i hi) (hV j hj) hδ (ho i hi j hj hij) (b i) (b j)
  have hrow (i : ι) (hi : i ∈ s) :
      ‖inner ℂ (u i) (∑ j ∈ s, u j)‖ ≤
        C * d i + δ / 2 * (d i * M + V i * A) := by
    rw [inner_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hpair i hi)).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp [hi, M, A]
  have hsum : ‖∑ i ∈ s, u i‖ ^ 2 ≤ (C + δ * M) * A := by
    have hn (x : E) : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    rw [← hn, sum_inner]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hrow).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    unfold A M
    exact le_of_eq (by ring)
  change A ≤ (C + δ * M) * ‖f‖ ^ 2
  rcases hA.eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    A * A = ‖inner ℂ (∑ i ∈ s, u i) f‖ ^ 2 := by
      rw [hu, Complex.norm_real, Real.norm_of_nonneg hA, sq]
    _ ≤ (‖∑ i ∈ s, u i‖ * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖f‖)).trans (le_of_eq (by ring))

end Gram

/-- Choose a single index simultaneously for both lower levels and both
prime windows. The reference weight w is dominated by K times each actual
weight V. The strict budget compares the sum of four Bessel bounds with the
mass of the reference weights times the squared error tolerance. -/
theorem four_family_gram_selection
    {E : Fin 4 → Type*} [∀ a, SeminormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℂ (E a)]
    (s : Finset ι) (w : ι → ℝ) (V : Fin 4 → ι → ℝ)
    (f : ∀ a, E a) (D : ∀ a, ι → Set (E a))
    {C δ K M F τ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hV : ∀ a, ∀ i ∈ s, 0 ≤ V a i) (hcomp : ∀ a, ∀ i ∈ s, w i ≤ K * V a i)
    (hM : ∀ a, ∑ i ∈ s, V a i ≤ M) (hf : ∀ a, ‖f a‖ ^ 2 ≤ F)
    (hne : ∀ a i, (D a i).Nonempty)
    (hd : ∀ a, ∀ i ∈ s, ∀ x ∈ D a i, V a i * ‖x‖ ^ 2 ≤ C)
    (ho : ∀ a, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ x ∈ D a i, ∀ y ∈ D a j, ‖inner ℂ x y‖ ≤ δ)
    (hbudget : 4 * (K * ((C + δ * M) * F)) < (∑ i ∈ s, w i) * τ ^ 2) :
    ∃ i ∈ s, ∀ a, ∀ x ∈ D a i, ‖inner ℂ x (f a)‖ ≤ τ := by
  have chooseTest (a : Fin 4) (i : ι) :
      ∃ x ∈ D a i, (∃ y ∈ D a i, τ < ‖inner ℂ y (f a)‖) → τ < ‖inner ℂ x (f a)‖ := by
    by_cases h : ∃ y ∈ D a i, τ < ‖inner ℂ y (f a)‖
    · obtain ⟨x, hx, hbad⟩ := h
      exact ⟨x, hx, fun _ => hbad⟩
    · obtain ⟨x, hx⟩ := hne a i
      exact ⟨x, hx, fun h' => (h h').elim⟩
  choose v hv hbad using chooseTest
  let cost (a : Fin 4) (i : ι) := K * (V a i * ‖inner ℂ (v a i) (f a)‖ ^ 2)
  have bound (a : Fin 4) : ∑ i ∈ s, cost a i ≤ K * ((C + δ * M) * F) := by
    unfold cost
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK
    refine (weighted_gram_bessel s (V a) (v a) (f a) hC hδ (hV a)
      (fun i hi => hd a i hi _ (hv a i))
      (fun i hi j hj hij => ho a i hi j hj hij _ (hv a i) _ (hv a j))).trans ?_
    have hm : 0 ≤ M := (Finset.sum_nonneg (hV a)).trans (hM a)
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM a) hδ))
      (hf a) (sq_nonneg _) (by positivity)
  by_contra! hnone
  have cover (i : ι) (hi : i ∈ s) : w i * τ ^ 2 ≤ ∑ a, cost a i := by
    obtain ⟨a, x, hx, hex⟩ := hnone i hi
    have ht := hbad a i ⟨x, hx, hex⟩
    calc
      _ ≤ w i * ‖inner ℂ (v a i) (f a)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ ht.le _) (hw i hi)
      _ ≤ cost a i := by
        unfold cost
        rw [← mul_assoc K]
        exact mul_le_mul_of_nonneg_right (hcomp a i hi) (sq_nonneg _)
      _ ≤ _ := Finset.single_le_sum
        (f := fun b => cost b i) (fun b _ => mul_nonneg hK
          (mul_nonneg (hV b i hi) (sq_nonneg _))) (Finset.mem_univ a)
  apply (not_le_of_gt hbudget)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum cover).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ => bound a)).trans ?_
  simp [Finset.sum_const, nsmul_eq_mul]

end SarnakK
