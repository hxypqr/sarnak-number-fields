module

public import SarnakK.RecordFit
public import SarnakK.Resample
public import SarnakK.RecordExtension

/-!
# Exceptional rows for the common record

Freeze the residue of one row. Each other row now contributes a
nonnegative function of a separate coordinate. Its magnitude is bounded
by the pair overlap, and its expectation by the single-row mass. A
one-sided exponential estimate and a union bound control all rows at once.
-/

@[expose] public section
namespace SarnakK.RecordFit
open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I]
variable {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

private lemma exp_le_linear {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1/2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos u)] at h
  have h₁ : 1 ≤ (1 + 2 * u) * (-u + 1) := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hs)]
  calc
    _ ≤ ((1 + 2 * u) * (-u + 1)) * Real.exp u :=
      le_mul_of_one_le_left (Real.exp_pos _).le h₁
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) h

private lemma factor_coordinates (f : ∀ i, Z i → ℝ) (s : Finset I) :
    (𝔼 z : (∀ i, Z i), ∏ i ∈ s, f i (z i)) = ∏ i ∈ s, (𝔼 x, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Fintype.expect_const]
  | @insert i s hi ih =>
    let F (z : ∀ i, Z i) := ∏ j ∈ s, f j (z j)
    have he (z : ∀ i, Z i) (x : Z i) :
        (∏ j ∈ insert i s, f j (Function.update z i x j)) = f i x * F z := by
      rw [Finset.prod_insert hi, Function.update_self]
      apply congrArg (fun r => f i x * r)
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji]
    rw [← expect_resample (fun z : ∀ i, Z i => ∏ j ∈ insert i s, f j (z j)) i]
    simp only [he, ← Finset.expect_mul, ← Finset.mul_expect]
    unfold F
    rw [ih, Finset.prod_insert hi]

variable [Nonempty I]

/-- The normalization includes all indices, including any identically zero
coordinate. Each unnormalized summand is at most card I times b. -/
theorem independent_row_tail (g : ∀ i, Z i → ℝ) {C b : ℝ} (hb : 0 < b)
    (hlo : ∀ i x, 0 ≤ g i x)
    (hhi : ∀ i x, g i x ≤ (Fintype.card I : ℝ) * b)
    (hm : ∀ i, (𝔼 x, g i x) ≤ C) :
    (𝔼 z : (∀ i, Z i), if (𝔼 i, g i (z i)) ≤ 4 * C then (0 : ℝ) else 1) ≤
      Real.exp (-C / b) := by
  let M := (Fintype.card I : ℝ)
  have hM : 0 < M := by unfold M; positivity
  let t := 1 / (2 * (M * b))
  have ht : 0 < t := by unfold t; positivity
  let f (i : I) (x : Z i) := Real.exp (t * g i x)
  have hfixed (i : I) : (𝔼 x, f i x) ≤ Real.exp (2 * t * C) := by
    have hpoint (x : Z i) : f i x ≤ 1 + 2 * t * g i x := by
      rw [mul_assoc]
      apply exp_le_linear (mul_nonneg ht.le (hlo i x))
      refine (mul_le_mul_of_nonneg_left (hhi i x) ht.le).trans_eq ?_
      change t * (M * b) = 1 / 2
      unfold t
      field_simp
    refine (Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpoint x)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    linarith only [mul_le_mul_of_nonneg_left (hm i) (by positivity : 0 ≤ 2 * t),
      Real.add_one_le_exp (2 * t * C)]
  have hprod : (𝔼 z : (∀ i, Z i), ∏ i, f i (z i)) ≤ Real.exp (M * (2 * t * C)) := by
    rw [factor_coordinates]
    have hnn (i : I) : 0 ≤ 𝔼 x, f i x :=
      Finset.expect_nonneg (fun x _ => (Real.exp_pos (t * g i x)).le)
    refine (Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfixed i)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  have hbound (z : ∀ i, Z i) :
      (if (𝔼 i, g i (z i)) ≤ 4 * C then (0 : ℝ) else 1) ≤
        Real.exp (-(t * (4 * C * M))) * ∏ i, f i (z i) := by
    unfold f
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    split
    · exact (Real.exp_pos _).le
    · rename_i h
      rw [Fintype.expect_eq_sum_div_card] at h
      have hh := (lt_div_iff₀ hM).mp (lt_of_not_ge h)
      apply Real.one_le_exp_iff.mpr
      linarith only [mul_le_mul_of_nonneg_left hh.le ht.le]
  refine (Finset.expect_le_expect (s := Finset.univ) (fun z _ => hbound z)).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold t
  field_simp
  <;> ring

variable [Fintype V] [Nonempty V]

/-- The exceptional probability is paid once for all records. The
diagonal row is omitted with the original denominator, as in `others`. -/
theorem row_bad_probability (W : V → ℝ) (k : ∀ i, Z i → V → ℝ)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hW : ∀ v, 0 ≤ W v) (hk : ∀ i x v, 0 ≤ k i x v)
    (hmean : ∀ i v, (𝔼 x, k i x v) = 1)
    (hs : ∀ i x, sites W (k i x) ≤ C)
    (hp : ∀ i j, i ≠ j → ∀ x y, sites W (fun v => k i x v * k j y v) ≤
      (Fintype.card I : ℝ) * b) :
    RecordExtension.badProb {z : ∀ i, Z i | ∀ i,
      sites W (fun v => k i (z i) v * others (fun j => k j (z j) v) i) ≤ 4 * C} ≤
      (Fintype.card I : ℝ) * Real.exp (-C / b) := by
  let Y (i : I) (z : ∀ j, Z j) :=
    sites W (fun v => k i (z i) v * others (fun j => k j (z j) v) i)
  let bad (i : I) (z : ∀ j, Z j) := if Y i z ≤ 4 * C then (0 : ℝ) else 1
  have hfrozen (i : I) (x : Z i) :
      (𝔼 z : (∀ j, Z j), bad i (Function.update z i x)) ≤ Real.exp (-C / b) := by
    let g (j : I) (y : Z j) :=
      if i = j then 0 else sites W (fun v => k i x v * k j y v)
    have hlo (j : I) (y : Z j) : 0 ≤ g j y := by
      unfold g
      split
      · exact le_rfl
      · exact Finset.expect_nonneg fun v _ =>
          mul_nonneg (hW v) (mul_nonneg (hk i x v) (hk j y v))
    have hhi (j : I) (y : Z j) : g j y ≤ (Fintype.card I : ℝ) * b := by
      unfold g
      split
      · positivity
      · exact hp i j (by assumption) x y
    have hm (j : I) : (𝔼 y, g j y) ≤ C := by
      by_cases hij : i = j
      · simpa only [g, ite_eq_left hij, Fintype.expect_const] using hC
      · simp only [g, ite_eq_right hij, sites]
        rw [Finset.expect_comm]
        simp only [← Finset.mul_expect, hmean, mul_one]
        exact hs i x
    have he (z : ∀ j, Z j) : Y i (Function.update z i x) = 𝔼 j, g j (z j) := by
      unfold Y sites others
      simp only [Function.update_self, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp only [ite_eq_left hij, mul_zero, Fintype.expect_const, g]
      · simp only [ite_eq_right hij, Function.update_of_ne (Ne.symm hij), g, sites]
    simp only [bad, he]
    exact independent_row_tail g hb hlo hhi hm
  have hrow (i : I) : (𝔼 z, bad i z) ≤ Real.exp (-C / b) := by
    rw [← expect_resample (bad i) i, Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => hfrozen i x)
  let G : Set (∀ i, Z i) := {z | ∀ i, Y i z ≤ 4 * C}
  have hnonneg (i : I) (z : ∀ j, Z j) : 0 ≤ bad i z := by
    unfold bad
    split <;> norm_num
  have hunion (z : ∀ i, Z i) :
      @ite ℝ (z ∈ G) (Classical.propDecidable _) 0 1 ≤ ∑ i, bad i z := by
    split
    · exact Finset.sum_nonneg fun i _ => hnonneg i z
    · rename_i h
      change ¬ ∀ i, Y i z ≤ 4 * C at h
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hbad : bad i z = 1 := ite_eq_right hi
      rw [← hbad]
      exact Finset.single_le_sum (f := fun j => bad j z)
        (fun j _ => hnonneg j z) (Finset.mem_univ i)
  change RecordExtension.badProb G ≤ _
  unfold RecordExtension.badProb
  refine (Finset.expect_le_expect (fun z _ => hunion z)).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SarnakK.RecordFit
