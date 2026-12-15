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
    _ ≤ 𝔼 p, 𝔼 q, (2 * f p q + 2 * f q p) := by
      refine Finset.expect_le_expect fun p _ => Finset.expect_le_expect fun q _ => ?_
      by_cases h : p = q
      · subst q
        simp [f]
      · simp only [f, ite_eq_right h, ite_eq_right (Ne.symm h)]
        exact (mul_le_mul_of_nonneg_left (through (A p) y (A q))
          (mul_nonneg (hk p) (hk q))).trans_eq (by ring)
    _ = 2 * (𝔼 p, 𝔼 q, f p q) + 2 * (𝔼 p, 𝔼 q, f q p) := by
      simp only [Finset.expect_add_distrib, Finset.mul_expect]
    _ = _ := by
      rw [Finset.expect_comm _ _ (fun p q => f q p), hf]
      ring

section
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

end

/-- Weighted squared distance on a row, or on the product of rows and sites. -/
def loss (w a b : V → ℝ) : ℝ := sites w (fun v => (a v - b v) ^ 2)

private lemma loss_via (w a b z : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    loss w a b ≤ 2 * loss w a z + 2 * loss w b z := by
  unfold loss sites
  simp only [Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun v _ => ?_
  exact (mul_le_mul_of_nonneg_left (through (a v) (z v) (b v)) (hw v)).trans_eq (by ring)

/-- Fit f to an anchor A using a as a competitor. Only the dictionary
pair (f,a) needs a one-sided change of weights. This applies first to
the composite rows (c = 1), then to the prime rows (c = 2), with the
composite row index included in the latter site space. -/
theorem fit_transfer (u w f a A Y : V → ℝ) (c δ : ℝ)
    (hu : ∀ v, 0 ≤ u v) (hw : ∀ v, 0 ≤ w v) (hc : 0 ≤ c)
    (hmin : loss u f A ≤ loss u a A)
    (hchange : loss w f a ≤ c * loss u f a + δ) :
    loss w f Y ≤ 16 * c * (loss u a Y + loss u A Y) + 2 * δ + 2 * loss w a Y := by
  have h : loss u f a ≤ 8 * (loss u a Y + loss u A Y) := by
    linarith only [loss_via u f a A hu, hmin, loss_via u a A Y hu]
  have h' := loss_via w f Y a hw
  have he : loss w Y a = loss w a Y := by
    unfold loss sites
    refine Finset.expect_congr rfl fun v _ => ?_
    ring
  rw [he] at h'
  have h'' : c * loss u f a ≤ 8 * (c * (loss u a Y + loss u A Y)) :=
    (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)
  rw [mul_assoc (16 : ℝ) c]
  linarith only [h', h'', hchange]

/-- Prefix removal. Supply the signed, dilated row values as A and the
prefix weights as w. Missing mass is placed at zero. -/
def prefixValue (w A : I → ℝ) : ℝ := sites w A / max 1 (common w)

theorem abs_prefixValue_le (w A : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i, |A i| ≤ 1) : |prefixValue w A| ≤ 1 := by
  have hm : 0 < max 1 (common w) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold prefixValue
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
  refine le_trans ?_ (le_max_right _ _)
  unfold sites common
  rw [abs_le]
  constructor
  · rw [← Finset.expect_neg_distrib]
    refine Finset.expect_le_expect fun i _ => ?_
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (abs_le.mp (hA i)).1 (hw i)
  · exact Finset.expect_le_expect fun i _ => mul_le_of_le_one_right (hw i) (abs_le.mp (hA i)).2

/-- Jensen's estimate with the explicit cost of missing mass. No lower
bound on the total weight is needed, including when every weight is zero. -/
theorem prefixValue_error (w A : I → ℝ) (y : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : |y| ≤ 1) :
    (prefixValue w A - y) ^ 2 ≤ fit w A y + |1 - common w| := by
  let m := max 1 (common w)
  let c := prefixValue w A
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hgap : 0 ≤ m - common w := sub_nonneg.mpr (le_max_right _ _)
  have hcost : m - common w ≤ |1 - common w| := by
    unfold m
    rcases le_total (common w) 1 with h | h
    · rw [max_eq_left h]
      exact le_abs_self _
    · rw [max_eq_right h, sub_self]
      exact abs_nonneg _
  have hc : c * m = sites w A := (eq_div_iff hm'.ne').mp rfl
  have hd : fit w A y - fit w A c =
      2 * (c - y) * sites w A + (y ^ 2 - c ^ 2) * common w := by
    unfold fit sites common
    simp only [← Finset.expect_sub_distrib, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun i _ => ?_
    ring
  rw [← hc] at hd
  have he : m * (c - y) ^ 2 + fit w A c + (m - common w) * c ^ 2 =
      fit w A y + (m - common w) * y ^ 2 := by
    linear_combination -hd
  have hpos : 0 ≤ fit w A c :=
    Finset.expect_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hy' : y ^ 2 ≤ 1 := by nlinarith only [sq_abs y, hy, abs_nonneg y]
  change (c - y) ^ 2 ≤ _
  linarith only [he, hpos, mul_nonneg hgap (sq_nonneg c),
    le_mul_of_one_le_left (sq_nonneg (c - y)) hm,
    (mul_le_of_le_one_right hgap hy').trans hcost]

end SarnakK.RecordFit
