module

public import Mathlib

/-!
# A finite sieve bound from moments of bounded order

We keep the weights in the induction. Removing a prime splits the
discrepancy into two discrepancies on the smaller set. The second
uses the original weights times the removed local factor, so it
only needs moments up to one order less.
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiSieve
open scoped Classical BigOperators

private theorem sieve_budget (n k : ℕ) (E V a u : ℝ) (he : 0 ≤ E) (hv : 0 ≤ V) :
    ((n:ℝ)+1)^(k+1) * E + 2 * V * (2:ℝ)⁻¹^(k+1) * Real.exp (2*u) +
    (((n:ℝ)+1)^k * E + 2 * (V*a) * (2:ℝ)⁻¹^k * Real.exp (2*u)) ≤
    ((n:ℝ)+1+1)^(k+1) * E + 2 * V * (2:ℝ)⁻¹^(k+1) * Real.exp (2*(a+u)) := by
  rw [add_add_add_comm,← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ he) ?_
  · rw [pow_succ,pow_succ,← mul_one (((n:ℝ)+1)^k)]
    exact (show ((n:ℝ)+1)^k * 1 * (n+1) + (n+1)^k * 1 =
        ((n:ℝ)+1)^k * (n+1+1) by ring).trans_le
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity))
  rw [mul_add 2 a u,Real.exp_add]
  calc
    _ = 2 * V * (2:ℝ)⁻¹^(k+1) * ((2*a+1) * Real.exp (2*u)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le) (by positivity)

private theorem sieve_zero {X : Type} (D : Finset X) (P : Finset ℕ)
    (f : ℕ → X → ℝ) (a : ℕ → ℝ) (w : X → ℝ) {V E : ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : 0 ≤ V)
    (hf : ∀ p ∈ P, ∀ x ∈ D, f p x ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ p ∈ P, a p ∈ Set.Icc (0:ℝ) 1)
    (h : |(∑ x ∈ D, w x) - V| ≤ E) :
    |(∑ x ∈ D, w x * ∏ p ∈ P, (1 - f p x)) - V * (∏ p ∈ P, (1 - a p))| ≤
      E + 2 * V * Real.exp (2 * ∑ p ∈ P, a p) := by
  have hx (x : X) (h : x ∈ D) : (∏ p ∈ P, (1 - f p x)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hf p hp x h).2,
      Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (hf p hp x h).2)
        (fun p hp => sub_le_self _ (hf p hp x h).1)⟩
  have hy : (∏ p ∈ P, (1 - a p)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun p hp => sub_nonneg.mpr (ha p hp).2,
      Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (ha p hp).2)
        (fun p hp => sub_le_self _ (ha p hp).1)⟩
  have hu : 0 ≤ ∑ p ∈ P, a p := Finset.sum_nonneg fun p hp => (ha p hp).1
  have he := Real.one_le_exp (show 0 ≤ 2 * ∑ p ∈ P, a p by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Finset.sum_nonneg (fun x h => mul_nonneg (hw x h) (hx x h).1)),
    abs_of_nonneg (mul_nonneg hv hy.1)]
  have hx' : (∑ x ∈ D, w x * ∏ p ∈ P, (1 - f p x)) ≤ ∑ x ∈ D, w x :=
    Finset.sum_le_sum fun x h => mul_le_of_le_one_right (hw x h) (hx x h).2
  linarith only [hx',(abs_le.mp h).2,mul_le_of_le_one_right hv hy.2,
    mul_le_mul_of_nonneg_left he hv]

theorem weighted_sieve {X : Type} (D : Finset X) (P : Finset ℕ) (f : ℕ → X → ℝ)
    (a : ℕ → ℝ) (w : X → ℝ) {V E : ℝ} (hw : ∀ x ∈ D, 0 ≤ w x)
    (hv : 0 ≤ V) (he : 0 ≤ E) (k : ℕ)
    (hf : ∀ p ∈ P, ∀ x ∈ D, f p x ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ p ∈ P, a p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ A ⊆ P, A.card ≤ k →
      |(∑ x ∈ D, w x * ∏ p ∈ A, f p x) - V * (∏ p ∈ A, a p)| ≤ E) :
    |(∑ x ∈ D, w x * ∏ p ∈ P, (1 - f p x)) - V * (∏ p ∈ P, (1 - a p))| ≤
      ((P.card:ℝ)+1)^k * E + 2 * V * (2:ℝ)⁻¹^k * Real.exp (2 * ∑ p ∈ P, a p) := by
  induction P using Finset.induction_on generalizing k w V with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_add,one_pow,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simpa using h ∅ (Finset.empty_subset _) (Nat.zero_le k)
  | @insert p P hp ih =>
    cases k with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,mul_one]
      exact sieve_zero D _ f a w hw hv hf ha (by simpa using h ∅ (Finset.empty_subset _) le_rfl)
    | succ k =>
      have hsub := Finset.subset_insert p P
      have hf' := fun q hq => hf q (hsub hq)
      have ha' := fun q hq => ha q (hsub hq)
      have h₁ := ih w hw hv (k+1) hf' ha'
        (fun A hA hk => h A (hA.trans hsub) hk)
      have h₂ := ih (fun x => w x * f p x)
        (fun x hx => mul_nonneg (hw x hx) (hf p (Finset.mem_insert_self _ _) x hx).1)
        (mul_nonneg hv (ha p (Finset.mem_insert_self _ _)).1) k hf' ha'
        (fun A hA hk => by
          have hn : p ∉ A := fun hm => hp (hA hm)
          have hh := h (insert p A) (Finset.insert_subset (Finset.mem_insert_self _ _)
            (hA.trans hsub)) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hk))
          simpa only [Finset.prod_insert hn,mul_assoc] using hh)
      rw [Finset.card_insert_of_notMem hp,Nat.cast_succ,Finset.sum_insert hp]
      refine le_trans ?_ (sieve_budget P.card k E V (a p) (∑ q ∈ P, a q) he hv)
      refine le_trans ?_ (add_le_add h₁ h₂)
      simp only [Finset.prod_insert hp,sub_mul,one_mul,mul_sub,mul_assoc,
        Finset.sum_sub_distrib]
      rw [sub_sub_sub_comm]
      exact abs_sub _ _

theorem sieve {X : Type} (D : Finset X) (P : Finset ℕ) (f : ℕ → X → ℝ)
    (a : ℕ → ℝ) {V E : ℝ} (hv : 0 ≤ V) (he : 0 ≤ E) (k : ℕ)
    (hf : ∀ p ∈ P, ∀ x ∈ D, f p x ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ p ∈ P, a p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ A ⊆ P, A.card ≤ k →
      |(∑ x ∈ D, ∏ p ∈ A, f p x) - V * (∏ p ∈ A, a p)| ≤ E) :
    |(∑ x ∈ D, ∏ p ∈ P, (1 - f p x)) - V * (∏ p ∈ P, (1 - a p))| ≤
      ((P.card:ℝ)+1)^k * E + 2 * V * (2:ℝ)^(-(k:ℤ)) * Real.exp (2 * ∑ p ∈ P, a p) := by
  simpa only [one_mul,zpow_neg,zpow_natCast,inv_pow] using
    weighted_sieve D P f a (fun _ => 1) (fun _ _ => zero_le_one) hv he k hf ha
      (by simpa only [one_mul] using h)

end SarnakK.KaiSieve
