module

public import SarnakK.PeelingProcess

/-!
# Prefix bounds for external edge deletions

Before each round of pruning, the external kernel loses at most δ in
edge mass. The cumulative external losses telescope. Pruning then takes
place relative to the original degrees for all rounds simultaneously.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

theorem decreasing_on_rounds {J : ℕ} (T : ℕ → V → V → ℝ)
    (hdec : ∀ k < J, ∀ x y, T (k + 1) x y ≤ T k x y)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ J) : ∀ x y, T k x y ≤ T j x y := by
  induction k with
  | zero =>
    have h : j = 0 := by omega
    subst j
    exact fun _ _ => le_rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst j
      exact fun _ _ => le_rfl
    have hprev := ih (by omega) (by omega)
    exact fun x y => (hdec k hk x y).trans (hprev x y)

variable [Fintype V]

def externalLoss (m : ℝ) (T U : V → V → ℝ) : ℝ :=
  m * ∑ x, m * ∑ y, (T x y - U x y)

theorem externalLoss_add (m : ℝ) (T U W : V → V → ℝ) :
    externalLoss m T U + externalLoss m U W = externalLoss m T W := by
  simp only [externalLoss, Finset.sum_sub_distrib, mul_sub]
  ring

theorem externalLoss_prefix (m : ℝ) (T : ℕ → V → V → ℝ) (k : ℕ) :
    externalLoss m (T 0) (T k) =
      ∑ j ∈ Finset.range k, externalLoss m (T j) (T (j + 1)) := by
  induction k with
  | zero => simp [externalLoss]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (externalLoss_add m (T 0) (T k) (T (k + 1))).symm

theorem externalLoss_le {m δ : ℝ} {J : ℕ} (T : ℕ → V → V → ℝ)
    (hstep : ∀ j < J, externalLoss m (T j) (T (j + 1)) ≤ δ)
    (k : ℕ) (hk : k ≤ J) : externalLoss m (T 0) (T k) ≤ (k : ℝ) * δ := by
  rw [externalLoss_prefix]
  calc
    _ ≤ ∑ _j ∈ Finset.range k, δ := Finset.sum_le_sum fun j hj =>
      hstep j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- No hypothesis is needed after round J. The deletion sets are
nested and minimal, and their mass is bounded at every prefix by the
same constant times the number of rounds actually elapsed. -/
theorem finite_peeling_rounds {m t C ε δ b : ℝ} {J : ℕ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * ((J : ℝ) * δ) + t * m ≤ t * b)
    (T : ℕ → V → V → ℝ) (E : V → V → ℝ)
    (hp : ∀ k ≤ J, ∀ x y, 0 ≤ T k x y)
    (hdec : ∀ k < J, ∀ x y, T (k + 1) x y ≤ T k x y)
    (hstep : ∀ k < J, externalLoss m (T k) (T (k + 1)) ≤ δ)
    (hdom : ∀ x y, T 0 x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (A : Finset V) :
    ∃ R : ℕ → Finset V, (∀ k, R k ⊆ A) ∧ (∀ j k, j ≤ k → R j ⊆ R k) ∧
      (∀ k ≤ J, t * mass m (R k) ≤ 4 * ((k : ℝ) * δ)) ∧
      (∀ k ≤ J, halfRows m t (T 0) (T k) A (R k)) ∧
      (∀ k ≤ J, ∀ Z ⊆ A, halfRows m t (T 0) (T k) A Z → R k ⊆ Z) := by
  let U (k : ℕ) := T (min k J)
  have hu (k : ℕ) (hk : k ≤ J) : U k = T k := by simp only [U, min_eq_left hk]
  have hle (k : ℕ) (hk : k ≤ J) := decreasing_on_rounds T hdec 0 k (Nat.zero_le k) hk
  have hanti (j k : ℕ) (hjk : j ≤ k) : ∀ x y, U k x y ≤ U j x y :=
    decreasing_on_rounds T hdec (min j J) (min k J)
      (le_min ((min_le_left _ _).trans hjk) (min_le_right _ _)) (min_le_right _ _)
  have hsmall (k : ℕ) (hk : k ≤ J) : (k : ℝ) * δ ≤ (J : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ
  have hext (k : ℕ) : externalLoss m (T 0) (U k) ≤ (J : ℝ) * δ :=
    (externalLoss_le T hstep (min k J) (min_le_right _ _)).trans (hsmall _ (min_le_right _ _))
  obtain ⟨R,hA,hinc,_,hdeg,hminimal⟩ := peeling_rounds hm ht hc
    (mul_nonneg (Nat.cast_nonneg J) hδ) hε hb hgap (T 0) E U
    (fun k => hp _ (min_le_right k J)) (fun k => hle _ (min_le_right k J))
    hanti hext hdom hE A
  refine ⟨R,hA,hinc,?_,?_,?_⟩
  · intro k hk
    have hmin := hminimal k
    rw [hu k hk] at hmin
    have hsub := hmin _ (forced_subset m t (T 0) (T k) A)
      (forced_half_rows hm t (T 0) (T k) (hp k hk) A)
    have hmass : mass m (R k) ≤ mass m (forced m t (T 0) (T k) A) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) hm
    have hgap' : 4 * ((k : ℝ) * δ) + t * m ≤ t * b := by
      linarith only [hgap, hsmall k hk]
    exact (mul_le_mul_of_nonneg_left hmass ht.le).trans
      (forced_budget hm ht hc (mul_nonneg (Nat.cast_nonneg k) hδ) hε hb hgap'
        (T 0) (T k) E (hp k hk) (hle k hk) (externalLoss_le T hstep k hk) hdom hE A)
  · intro k hk
    rw [← hu k hk]
    exact hdeg k
  · intro k hk
    rw [← hu k hk]
    exact hminimal k

end SarnakK.RobustSet
