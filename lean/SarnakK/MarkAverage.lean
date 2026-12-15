module

public import SarnakK.RecordFit
public import SarnakK.Resample

/-!
# Signed discrepancies of a fixed record

At distinct indices a product of two marks has mean one.  For equal indices
the squared row difference vanishes without any second moment assumption.
All estimates hold before choosing a record as a function of the marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Z : I → Type}

section
variable [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

theorem mark_mean (k : ∀ i, Z i → V → ℝ) (hk : ∀ i v, (𝔼 x, k i x v) = 1)
    (p : I) (v : V) : (𝔼 z : (∀ j, Z j), k p (z p) v) = 1 := by
  rw [← expect_resample (Z := Z) (fun z => k p (z p) v) p]
  simp only [Function.update_self, hk, Fintype.expect_const]

theorem mark_pair (k : ∀ i, Z i → V → ℝ) (hk : ∀ i v, (𝔼 x, k i x v) = 1)
    {p q : I} (hpq : p ≠ q) (v : V) :
    (𝔼 z : (∀ j, Z j), k p (z p) v * k q (z q) v) = 1 := by
  rw [← expect_resample (Z := Z) (fun z => k p (z p) v * k q (z q) v) p]
  simp only [Function.update_self, Function.update_of_ne hpq.symm, ← Finset.expect_mul,
    hk, one_mul, mark_mean k hk]

variable [Fintype V]

theorem pairBias_expect (W : V → ℝ) (k : ∀ i, Z i → V → ℝ) (A : V → I → ℝ)
    (hk : ∀ i v, (𝔼 x, k i x v) = 1) :
    (𝔼 z : (∀ i, Z i), sites W (fun v => pairBias (fun i => k i (z i) v) (A v))) = 0 := by
  have hv (v : V) :
      (𝔼 z : (∀ i, Z i), pairBias (fun i => k i (z i) v) (A v)) = 0 := by
    simp only [pairBias, Finset.expect_sub_distrib, Fintype.expect_const]
    apply sub_eq_zero.mpr
    symm
    unfold pairs
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun p _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun q _ => ?_
    by_cases h : p = q
    · subst q
      simp
    · rw [← Finset.expect_mul, mark_pair k hk h v, one_mul (1 : ℝ)]
  unfold sites
  rw [Finset.expect_comm]
  simp only [← Finset.mul_expect, hv, mul_zero, Finset.expect_const_zero]

theorem singleBias_expect (W : V → ℝ) (k : ∀ i, Z i → V → ℝ) (A : V → I → ℝ)
    (hk : ∀ i v, (𝔼 x, k i x v) = 1) :
    (𝔼 z : (∀ i, Z i), sites W (fun v => singleBias (fun i => k i (z i) v) (A v))) = 0 := by
  have hv (v : V) :
      (𝔼 z : (∀ i, Z i), singleBias (fun i => k i (z i) v) (A v)) = 0 := by
    simp only [singleBias, Finset.expect_sub_distrib, Fintype.expect_const]
    apply sub_eq_zero.mpr
    unfold fit
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun p _ => ?_
    rw [← Finset.expect_mul, mark_mean k hk]
  unfold sites
  rw [Finset.expect_comm]
  simp only [← Finset.mul_expect, hv, mul_zero, Finset.expect_const_zero]

end

/-- Changing one coordinate affects just one row in the signed spatial average.
The normalization is the original number of rows. -/
theorem singleBias_update [Nonempty I] [Fintype V] (W : V → ℝ) (k : ∀ i, Z i → V → ℝ)
    (A : V → I → ℝ) {B : ℝ} (hW : ∀ v, 0 ≤ W v) (hk : ∀ i x v, 0 ≤ k i x v)
    (hA : ∀ v i, |A v i| ≤ 1) (hB : ∀ i x, sites W (k i x) ≤ B)
    (z : ∀ i, Z i) (i : I) (x : Z i) :
    |sites W (fun v => singleBias (fun j => k j (Function.update z i x j) v) (A v)) -
      sites W (fun v => singleBias (fun j => k j (z j) v) (A v))| ≤
      8 * B / Fintype.card I := by
  let r (j : I) (y : Z j) :=
    sites W (fun v => k j y v * (A v j - common (A v)) ^ 2)
  have hr (y : Z i) : 0 ≤ r i y ∧ r i y ≤ 4 * B := by
    constructor
    · exact Finset.expect_nonneg fun v _ =>
        mul_nonneg (hW v) (mul_nonneg (hk i y v) (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB i y) (by norm_num : (0 : ℝ) ≤ 4))
    unfold r sites
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun v _ => ?_
    have hc : |common (A v)| ≤ 1 := by
      unfold common
      rw [abs_le]
      constructor
      · calc
          _ = 𝔼 _j : I, (-1 : ℝ) := (Fintype.expect_const _).symm
          _ ≤ _ := Finset.expect_le_expect fun j _ => (abs_le.mp (hA v j)).1
      · calc
          _ ≤ 𝔼 _j : I, (1 : ℝ) := Finset.expect_le_expect fun j _ => (abs_le.mp (hA v j)).2
          _ = _ := Fintype.expect_const _
    have hsq : (A v i - common (A v)) ^ 2 ≤ 4 := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hA v i)
      obtain ⟨hl', hu'⟩ := abs_le.mp hc
      calc
        _ ≤ (2 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (hk i y v))
      (hW v)).trans_eq (by ring)
  have hf (t : ∀ j, Z j) :
      sites W (fun v => singleBias (fun j => k j (t j) v) (A v)) =
      (𝔼 j, r j (t j)) - sites W (fun v => fit (fun _ => 1) (A v) (common (A v))) := by
    simp only [r, sites, singleBias, fit, mul_sub, Finset.expect_sub_distrib, Finset.mul_expect]
    rw [Finset.expect_comm]
  have hc (a b c : ℝ) : a - c - (b - c) = a - b := by ring
  rw [hf, hf, hc, ← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_single i]
  · have hcard : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    have habs : |(Fintype.card I : ℝ)| = (Fintype.card I : ℝ) := abs_of_nonneg hcard
    rw [Function.update_self, abs_div, habs]
    apply div_le_div_of_nonneg_right _ hcard
    rw [abs_le]
    constructor <;> linarith only [(hr x).1, (hr x).2, (hr (z i)).1, (hr (z i)).2]
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · simp

end SarnakK.RecordFit
