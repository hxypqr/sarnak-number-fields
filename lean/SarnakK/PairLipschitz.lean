module

public import SarnakK.RecordFit
public import SarnakK.RecordExtension

/-!
# Changing residues in the two-mark test

Each ordered pair that changes is incident to a changed prime. Charge
its absolute change to the sum of the two endpoint values. This only
uses row bounds at the two good samples, with no intermediate samples.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit

open scoped BigOperators Classical

variable {I V : Type} [Fintype I]

/-- Contribution of one coordinate to Hamming distance. -/
def changed {α : Type} (x y : α) : ℝ := if x = y then 0 else 1

private theorem changed_nonneg {α : Type} (x y : α) : 0 ≤ changed x y := by
  unfold changed
  split <;> norm_num

def hamming {Z : I → Type} (x y : ∀ i, Z i) : ℝ := ∑ i, changed (x i) (y i)

theorem hamming_distance (Z : I → Type) :
    RecordExtension.Distance (hamming (Z := Z)) := by
  constructor
  · intro x y
    exact Finset.sum_nonneg fun i _ => changed_nonneg (x i) (y i)
  · intro x
    simp [hamming, changed]
  · intro x y
    unfold hamming
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [changed, eq_comm]
  · intro x y z
    unfold hamming
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : x i = y i
    · simp [h, changed]
    · by_cases h' : y i = z i
      · simp [← h', changed]
      · unfold changed
        rw [ite_eq_right h, ite_eq_right h']
        split <;> norm_num

variable {Z : I → Type}

theorem hamming_one (i : I) (z y : ∀ i, Z i) (h : ∀ j, j ≠ i → z j = y j) :
    hamming z y ≤ 1 := by
  unfold hamming
  rw [Finset.sum_eq_single i]
  · unfold changed
    split <;> norm_num
  · intro j _ hj
    simp [changed, h j hj]
  · simp

private theorem matrix_bound (z y : ∀ i, Z i) (P Q : I → I → ℝ) (B : ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j)
    (sp : ∀ i j, P i j = P j i) (sq : ∀ i j, Q i j = Q j i)
    (rp : ∀ i, (𝔼 j, P i j) ≤ 4 * B) (rq : ∀ i, (𝔼 j, Q i j) ≤ 4 * B)
    (heq : ∀ i j, z i = y i → z j = y j → P i j = Q i j) :
    |(𝔼 i, 𝔼 j, P i j) - (𝔼 i, 𝔼 j, Q i j)| ≤
      16 * B / (Fintype.card I : ℝ) * hamming z y := by
  let e (i : I) := changed (z i) (y i)
  let T (i j : I) := e i * (P i j + Q i j)
  have ht (i j : I) : 0 ≤ T i j :=
    mul_nonneg (changed_nonneg _ _) (add_nonneg (hp i j) (hq i j))
  have hpair (i j : I) : |P i j - Q i j| ≤ T i j + T j i := by
    have h : |P i j - Q i j| ≤ P i j + Q i j := by
      rw [abs_le]
      constructor <;> linarith only [hp i j, hq i j]
    by_cases hi : z i = y i
    · by_cases hj : z j = y j
      · rw [heq i j hi hj, sub_self, abs_zero]
        exact add_nonneg (ht i j) (ht j i)
      · have hji : T j i = P i j + Q i j := by
          simp only [T, e, changed, ite_eq_right hj, one_mul, sp j i, sq j i]
        rw [hji]
        exact h.trans (le_add_of_nonneg_left (ht i j))
    · have hij : T i j = P i j + Q i j := by
        simp only [T, e, changed, ite_eq_right hi, one_mul]
      rw [hij]
      exact h.trans (le_add_of_nonneg_right (ht j i))
  have hrow : (𝔼 i, 𝔼 j, T i j) ≤ 8 * B * (𝔼 i, e i) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun i _ => ?_
    unfold T
    rw [← Finset.mul_expect, Finset.expect_add_distrib]
    have h : (𝔼 j, P i j) + (𝔼 j, Q i j) ≤ 8 * B := by
      linarith only [rp i, rq i]
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ e i from changed_nonneg _ _)).trans_eq
      (by ring)
  calc
    _ ≤ 𝔼 i, 𝔼 j, (T i j + T j i) := by
      simp only [← Finset.expect_sub_distrib]
      rw [abs_le]
      constructor
      · simp only [← Finset.expect_neg_distrib]
        exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ =>
          (abs_le.mp (hpair i j)).1
      · exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ =>
          (abs_le.mp (hpair i j)).2
    _ = 2 * (𝔼 i, 𝔼 j, T i j) := by
      simp only [Finset.expect_add_distrib]
      rw [Finset.expect_comm _ _ (fun i j => T j i), two_mul]
    _ ≤ 2 * (8 * B * (𝔼 i, e i)) := mul_le_mul_of_nonneg_left hrow (by norm_num)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card]
      unfold hamming e
      ring

variable [Fintype V]

private def entry (k : ∀ i, Z i → V → ℝ) (W : V → ℝ) (A : V → I → ℝ)
    (z : ∀ i, Z i) (i j : I) : ℝ :=
  sites W (fun v => k i (z i) v * k j (z j) v * (A v i - A v j) ^ 2)

private theorem entry_mean (k : ∀ i, Z i → V → ℝ) (W : V → ℝ) (A : V → I → ℝ)
    (z : ∀ i, Z i) :
    sites W (fun v => pairs (fun i => k i (z i) v) (A v)) =
      𝔼 i, 𝔼 j, entry k W A z i j := by
  unfold entry pairs sites
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [Finset.expect_comm]

omit [Fintype I] in
private theorem entry_nonneg (k : ∀ i, Z i → V → ℝ) (W : V → ℝ) (A : V → I → ℝ)
    (hk : ∀ i x v, 0 ≤ k i x v) (hW : ∀ v, 0 ≤ W v) (z : ∀ i, Z i) (i j : I) :
    0 ≤ entry k W A z i j := by
  unfold entry sites
  exact Finset.expect_nonneg fun v _ => mul_nonneg (hW v) (mul_nonneg
    (mul_nonneg (hk i (z i) v) (hk j (z j) v)) (sq_nonneg _))

omit [Fintype I] in
private theorem entry_symm (k : ∀ i, Z i → V → ℝ) (W : V → ℝ) (A : V → I → ℝ)
    (z : ∀ i, Z i) (i j : I) : entry k W A z i j = entry k W A z j i := by
  unfold entry sites
  refine Finset.expect_congr rfl fun v _ => ?_
  ring

private theorem entry_row (k : ∀ i, Z i → V → ℝ) (W : V → ℝ) (A : V → I → ℝ)
    (B : ℝ) (hk : ∀ i x v, 0 ≤ k i x v) (hW : ∀ v, 0 ≤ W v)
    (hA : ∀ v i, |A v i| ≤ 1) (z : ∀ i, Z i)
    (hz : ∀ i, sites W (fun v => k i (z i) v * others (fun j => k j (z j) v) i) ≤ B)
    (i : I) : (𝔼 j, entry k W A z i j) ≤ 4 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz i) (by norm_num : (0 : ℝ) ≤ 4))
  unfold entry sites others
  rw [Finset.expect_comm]
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp
  · simp only [ite_eq_right hij]
    have h : |A v i - A v j| ≤ 2 := by
      have hi := abs_le.mp (hA v i)
      have hj := abs_le.mp (hA v j)
      rw [abs_le]
      constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2]
    have hs : (A v i - A v j) ^ 2 ≤ 4 := by
      nlinarith only [h, abs_nonneg (A v i - A v j), sq_abs (A v i - A v j)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (mul_nonneg (hk i (z i) v) (hk j (z j) v))) (hW v)
      ).trans_eq (by ring)

/-- The good-event row criterion bounds the original two-mark test. -/
theorem pair_bound [Nonempty I] (k : ∀ i, Z i → V → ℝ) (W : V → ℝ)
    (A : V → I → ℝ) (B : ℝ) (hk : ∀ i x v, 0 ≤ k i x v) (hW : ∀ v, 0 ≤ W v)
    (hA : ∀ v i, |A v i| ≤ 1) (z : ∀ i, Z i)
    (hz : ∀ i, sites W (fun v => k i (z i) v * others (fun j => k j (z j) v) i) ≤ B) :
    |sites W (fun v => pairs (fun i => k i (z i) v) (A v))| ≤ 4 * B := by
  rw [entry_mean]
  have h : 0 ≤ 𝔼 i, 𝔼 j, entry k W A z i j :=
    Finset.expect_nonneg fun i _ => Finset.expect_nonneg fun j _ =>
      entry_nonneg k W A hk hW z i j
  rw [abs_of_nonneg h]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => entry_row k W A B hk hW hA z hz i

/-- Endpoint-only Lipschitz comparison on the good set. -/
theorem pair_lipschitz (k : ∀ i, Z i → V → ℝ) (W : V → ℝ)
    (A : V → I → ℝ) (B : ℝ) (hk : ∀ i x v, 0 ≤ k i x v) (hW : ∀ v, 0 ≤ W v)
    (hA : ∀ v i, |A v i| ≤ 1) (z y : ∀ i, Z i)
    (hz : ∀ i, sites W (fun v => k i (z i) v * others (fun j => k j (z j) v) i) ≤ B)
    (hy : ∀ i, sites W (fun v => k i (y i) v * others (fun j => k j (y j) v) i) ≤ B) :
    |sites W (fun v => pairs (fun i => k i (z i) v) (A v)) -
      sites W (fun v => pairs (fun i => k i (y i) v) (A v))| ≤
        16 * B / (Fintype.card I : ℝ) * hamming z y := by
  rw [entry_mean, entry_mean]
  refine matrix_bound z y (entry k W A z) (entry k W A y) B
    (entry_nonneg k W A hk hW z) (entry_nonneg k W A hk hW y)
    (entry_symm k W A z) (entry_symm k W A y)
    (entry_row k W A B hk hW hA z hz) (entry_row k W A B hk hW hA y hy) ?_
  intro i j hi hj
  unfold entry
  simp only [hi, hj]

end SarnakK.RecordFit
