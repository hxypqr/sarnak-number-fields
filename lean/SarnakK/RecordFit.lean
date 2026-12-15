module

public import Mathlib

/-!
# A common observation from marked prime rows

This is the deterministic step following the two uniform concentration
estimates in "One observation for all top primes". The pair average has
denominator M², with the diagonal contributing zero. The two discrepancies
are signed until after spatial averaging. Neither requires access to the
target word. The actual record can depend on all the marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [Fintype V]

/-- The common value at a site is the unmarked average of the hypothetical rows. -/
def common (A : I → ℝ) : ℝ := 𝔼 p, A p

/-- Omit the mark at p, retaining the original denominator M. -/
def others (k : I → ℝ) (p : I) : ℝ := 𝔼 q, if p = q then 0 else k q

def fit (k A : I → ℝ) (y : ℝ) : ℝ := 𝔼 p, k p * (A p - y) ^ 2

def doubleFit (k A : I → ℝ) (y : ℝ) : ℝ :=
  𝔼 p, k p * others k p * (A p - y) ^ 2

def pairs (k A : I → ℝ) : ℝ :=
  𝔼 p, 𝔼 q, k p * k q * (A p - A q) ^ 2

def pairBias (k A : I → ℝ) : ℝ := pairs (fun _ => 1) A - pairs k A

def singleBias (k A : I → ℝ) : ℝ :=
  fit k A (common A) - fit (fun _ => 1) A (common A)

def sites (W f : V → ℝ) : ℝ := 𝔼 v, W v * f v

private lemma through (x y z : ℝ) :
    (x - z) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (z - y) ^ 2 := by
  nlinarith only [sq_nonneg (x + z - 2 * y)]

/-- The comparison through y costs no diagonal square of a mark. -/
theorem pairs_le (k A : I → ℝ) (y : ℝ) (hk : ∀ p, 0 ≤ k p) :
    pairs k A ≤ 4 * doubleFit k A y := by
  let f (p q : I) := k p * (if p = q then 0 else k q) * (A p - y) ^ 2
  have hf : (𝔼 p, 𝔼 q, f p q) = doubleFit k A y := by
    unfold doubleFit
    refine Finset.expect_congr rfl fun p _ => ?_
    unfold f others
    rw [Finset.mul_expect, Finset.expect_mul]
  unfold pairs
  calc
    _ ≤ 𝔼 p, 𝔼 q, 2 * f p q + 2 * f q p := by
      refine Finset.expect_le_expect fun p _ => Finset.expect_le_expect fun q _ => ?_
      by_cases h : p = q
      · subst q
        simp [f]
      · simp only [f, if_neg h, if_neg (Ne.symm h)]
        exact (mul_le_mul_of_nonneg_left (through (A p) y (A q))
          (mul_nonneg (hk p) (hk q))).trans_eq (by ring)
    _ = 2 * (𝔼 p, 𝔼 q, f p q) + 2 * (𝔼 p, 𝔼 q, f q p) := by
      simp only [Finset.expect_add_distrib, Finset.mul_expect]
    _ = _ := by
      rw [Finset.expect_comm _ _ (fun p q => f q p), hf]
      ring

variable [Nonempty I]

/-- Unmarked pair distance is twice the variance of the row values. -/
theorem pairs_one (A : I → ℝ) :
    pairs (fun _ => 1) A = 2 * fit (fun _ => 1) A (common A) := by
  unfold pairs fit common
  simp only [one_mul, sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect, ← Finset.expect_mul]
  ring

theorem pointwise_bound (k A : I → ℝ) (y : ℝ) (hk : ∀ p, 0 ≤ k p) :
    fit k (fun _ => common A) y ≤
      4 * doubleFit k A y + 2 * fit k A y + pairBias k A + 2 * singleBias k A := by
  have h : fit k (fun _ => common A) y ≤ 2 * fit k A (common A) + 2 * fit k A y := by
    unfold fit
    simp only [Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun p _ => ?_
    exact (mul_le_mul_of_nonneg_left (through (common A) (A p) y) (hk p)).trans_eq (by ring)
  unfold pairBias singleBias
  linarith only [h, pairs_one A, pairs_le k A y hk]

private lemma aggregate (W a b c d e : V → ℝ) (hW : ∀ v, 0 ≤ W v)
    (h : ∀ v, a v ≤ 4 * b v + 2 * c v + d v + 2 * e v) :
    sites W a ≤ 4 * sites W b + 2 * sites W c + |sites W d| + 2 * |sites W e| := by
  have h₀ : sites W a ≤ 4 * sites W b + 2 * sites W c + sites W d + 2 * sites W e := by
    unfold sites
    simp only [Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun v _ => ?_
    exact (mul_le_mul_of_nonneg_left (h v) (hW v)).trans_eq (by ring)
  linarith only [h₀, le_abs_self (sites W d), le_abs_self (sites W e)]

/-- Spatial errors, with no normalization requirement on W or the marks. -/
theorem observation_bound (W Y : V → ℝ) (k A : V → I → ℝ)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ v p, 0 ≤ k v p) :
    sites W (fun v => fit (k v) (fun _ => common (A v)) (Y v)) ≤
      4 * sites W (fun v => doubleFit (k v) (A v) (Y v)) +
      2 * sites W (fun v => fit (k v) (A v) (Y v)) +
      |sites W (fun v => pairBias (k v) (A v))| +
      2 * |sites W (fun v => singleBias (k v) (A v))| :=
  aggregate W _ _ _ _ _ hW (fun v => pointwise_bound (k v) (A v) (Y v) (hk v))

/-- A record selected after observing every residue only needs to agree
with the fitted rows at hits. The two error bounds are uniform in the
record, and can themselves depend on the entire residue sample. -/
theorem adaptive_observation_bound {R : Type} (W Y : V → ℝ) (k fitted : V → I → ℝ)
    (A : R → V → I → ℝ) (σ : R)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ v p, 0 ≤ k v p)
    (hit : ∀ v p, k v p ≠ 0 → A σ v p = fitted v p)
    (δ₂ δ₁ : ℝ)
    (h₂ : ∀ r, |sites W (fun v => pairBias (k v) (A r v))| ≤ δ₂)
    (h₁ : ∀ r, |sites W (fun v => singleBias (k v) (A r v))| ≤ δ₁) :
    sites W (fun v => fit (k v) (fun _ => common (A σ v)) (Y v)) ≤
      4 * sites W (fun v => doubleFit (k v) (fitted v) (Y v)) +
      2 * sites W (fun v => fit (k v) (fitted v) (Y v)) + δ₂ + 2 * δ₁ := by
  have hf (v : V) : fit (k v) (A σ v) (Y v) = fit (k v) (fitted v) (Y v) := by
    unfold fit
    refine Finset.expect_congr rfl fun p _ => ?_
    by_cases hp : k v p = 0
    · simp [hp]
    · rw [hit v p hp]
  have hd (v : V) :
      doubleFit (k v) (A σ v) (Y v) = doubleFit (k v) (fitted v) (Y v) := by
    unfold doubleFit
    refine Finset.expect_congr rfl fun p _ => ?_
    by_cases hp : k v p = 0
    · simp [hp]
    · rw [hit v p hp]
  have h := observation_bound W Y k (A σ) hW hk
  simp only [hf, hd] at h
  linarith only [h, h₂ σ, h₁ σ]

end SarnakK.RecordFit
