module

public import Mathlib

/-!
# Bernoulli masks for the initial dictionary

Use the full powerset of the eligible sites.  The estimator is centred at the
truncated sum, so deleting a summand does not change the denominator.  Two
queries need not be independent: their covariance depends on the exact size of
their intersection.
-/

@[expose] public section
noncomputable section

namespace SarnakK.Sampling

open scoped Classical

variable {K : Type*} [DecidableEq K] {V A B : Finset K} {θ : ℝ}

/-- Probability of exactly the mask M, for M contained in V. -/
def mass (V : Finset K) (θ : ℝ) (M : Finset K) : ℝ :=
  (∏ _x ∈ M, θ) * ∏ _x ∈ V \ M, (1 - θ)

def keep (A M : Finset K) : ℝ := if A ⊆ M then 1 else 0

def fluct (θ : ℝ) (A M : Finset K) : ℝ := keep A M / θ ^ A.card - 1

theorem mass_nonneg (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (V M : Finset K) :
    0 ≤ mass V θ M :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hθ)
    (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr h1)

theorem inclusion_moment (hA : A ⊆ V) (θ : ℝ) :
    ∑ M ∈ V.powerset, mass V θ M * keep A M = θ ^ A.card := by
  let g : K → ℝ := fun x => if x ∈ A then 0 else 1 - θ
  calc
    _ = ∑ M ∈ V.powerset, (∏ _x ∈ M, θ) * ∏ x ∈ V \ M, g x := by
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases h : A ⊆ M
      · rw [keep, ite_eq_left h, mul_one, mass]
        apply congrArg ((∏ _x ∈ M, θ) * ·)
        refine Finset.prod_congr rfl fun x hx => ?_
        simp [g, show x ∉ A from fun ha => (Finset.mem_sdiff.mp hx).2 (h ha)]
      · obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp h
        have hz : ∏ y ∈ V \ M, g y = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hA hx, hn⟩) (by simp [g, hx])
        rw [keep, ite_eq_right h, hz, mul_zero, mul_zero]
    _ = ∏ x ∈ V, (θ + g x) := (Finset.prod_add (fun _ => θ) g V).symm
    _ = ∏ x ∈ V, (if x ∈ A then θ else 1) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A <;> simp [g, hx]
    _ = _ := by
      have he : V.filter (fun x => x ∈ A) = A := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hx => ⟨hA hx, hx⟩⟩
      rw [← Finset.prod_filter, he, Finset.prod_const]

theorem total_mass (V : Finset K) (θ : ℝ) : ∑ M ∈ V.powerset, mass V θ M = 1 := by
  simpa [keep] using inclusion_moment (Finset.empty_subset V) θ

theorem mean_zero (hA : A ⊆ V) (hθ : 0 < θ) :
    ∑ M ∈ V.powerset, mass V θ M * fluct θ A M = 0 := by
  simp only [fluct, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_div, inclusion_moment hA, total_mass, div_self (pow_ne_zero A.card hθ.ne'),
    sub_self]

theorem keep_union (A B M : Finset K) : keep (A ∪ B) M = keep A M * keep B M := by
  by_cases ha : A ⊆ M <;> by_cases hb : B ⊆ M <;>
    simp [keep, Finset.union_subset_iff, ha, hb]

theorem covariance (hA : A ⊆ V) (hB : B ⊆ V) (hθ : 0 < θ) :
    (∑ M ∈ V.powerset, mass V θ M * (fluct θ A M * fluct θ B M)) =
      1 / θ ^ (A ∩ B).card - 1 := by
  have h (M : Finset K) :
      mass V θ M * (fluct θ A M * fluct θ B M) =
      mass V θ M * keep (A ∪ B) M / (θ ^ A.card * θ ^ B.card) -
      mass V θ M * keep A M / θ ^ A.card -
      mass V θ M * keep B M / θ ^ B.card + mass V θ M := by
    rw [keep_union, fluct, fluct]
    ring
  have hp : θ ^ A.card * θ ^ B.card = θ ^ (A ∪ B).card * θ ^ (A ∩ B).card := by
    rw [← pow_add, ← pow_add, Finset.card_union_add_card_inter]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    inclusion_moment (Finset.union_subset hA hB), inclusion_moment hA, inclusion_moment hB,
    total_mass, hp]
  field_simp
  ring

theorem expected_size (V : Finset K) (θ : ℝ) :
    (∑ M ∈ V.powerset, mass V θ M * M.card) = V.card * θ := by
  have hc (M : Finset K) (hm : M ∈ V.powerset) :
      (M.card : ℝ) = ∑ x ∈ V, keep {x} M := by
    have he : V.filter (fun x => x ∈ M) = M := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx => ⟨(Finset.mem_powerset.mp hm) hx, hx⟩⟩
    simp only [keep, Finset.singleton_subset_iff, ← Finset.sum_filter, he,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = ∑ M ∈ V.powerset, ∑ x ∈ V, mass V θ M * keep {x} M := by
      refine Finset.sum_congr rfl fun M hm => ?_
      rw [hc M hm, Finset.mul_sum]
    _ = ∑ _x ∈ V, θ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      simpa using inclusion_moment (Finset.singleton_subset_iff.mpr hx) θ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A single mask simultaneously controls its size and a nonnegative cost.
Minimising the sum of the two rescaled costs avoids any strict tail bound. -/
theorem select_mask (hθ : 0 ≤ θ) (h1 : θ ≤ 1) {S E : ℝ} (hs : 0 < S) (he : 0 < E)
    (hsize : V.card * θ ≤ S) (cost : Finset K → ℝ) (hc : ∀ M, 0 ≤ cost M)
    (hcost : (∑ M ∈ V.powerset, mass V θ M * cost M) ≤ E) :
    ∃ M ⊆ V, (M.card : ℝ) ≤ 2 * S ∧ cost M ≤ 2 * E := by
  let score (M : Finset K) := (M.card : ℝ) * E + cost M * S
  have hne : V.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image V.powerset score hne
  have hscore : score M ≤ 2 * S * E := by
    calc
      _ = ∑ N ∈ V.powerset, mass V θ N * score M := by
        rw [← Finset.sum_mul, total_mass, one_mul]
      _ ≤ ∑ N ∈ V.powerset, mass V θ N * score N :=
        Finset.sum_le_sum fun N hn => mul_le_mul_of_nonneg_left (hmin N hn)
          (mass_nonneg hθ h1 V N)
      _ = (V.card * θ) * E + (∑ N ∈ V.powerset, mass V θ N * cost N) * S := by
        simp only [score, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
          expected_size]
      _ ≤ S * E + E * S :=
        add_le_add (mul_le_mul_of_nonneg_right hsize he.le)
          (mul_le_mul_of_nonneg_right hcost hs.le)
      _ = _ := by ring
  refine ⟨M, Finset.mem_powerset.mp hM, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ he
    exact (le_add_of_nonneg_right (mul_nonneg (hc M) hs.le)).trans hscore
  · apply le_of_mul_le_mul_right _ hs
    rw [mul_right_comm (2 : ℝ) E S]
    exact (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M.card) he.le)).trans hscore

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_error {x : ℝ} (hx : |x| ≤ 1) (z : ℝ) :
    (clip (x + z) - x) ^ 2 ≤ z ^ 2 := by
  obtain ⟨hL, hR⟩ := abs_le.mp hx
  rw [sq_le_sq, abs_le, clip]
  constructor
  · rw [le_sub_iff_add_le]
    apply le_max_of_le_right
    exact le_min (by linarith [abs_nonneg z]) (by linarith [neg_le_abs z])
  · rw [sub_le_iff_le_add]
    apply max_le
    · linarith [abs_nonneg z]
    · exact min_le_of_right_le (by linarith [le_abs_self z])

variable [Field K] {J D : Finset K} {i d : K}

/-- The sites consulted by a summand with divisor d. -/
def sites (J : Finset K) (i d : K) : Finset K := J.image (fun s => i + d * s)

theorem card_sites (J : Finset K) (i : K) (hd : d ≠ 0) :
    (sites J i d).card = J.card := by
  apply Finset.card_image_of_injective
  intro s t h
  exact mul_left_cancel₀ hd (add_left_cancel h)

/-- At most |J|² divisors, including d itself, can share a queried site. -/
theorem overlap_card (hJ : ∀ s ∈ J, s ≠ 0) (D : Finset K) (i d : K) :
    (D.filter (fun e => ¬ Disjoint (sites J i d) (sites J i e))).card ≤ J.card ^ 2 := by
  let candidates := (J ×ˢ J).image fun p => d * p.1 / p.2
  have hsub : D.filter (fun e => ¬ Disjoint (sites J i d) (sites J i e)) ⊆ candidates := by
    intro e he
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, ?_⟩
    exact (div_eq_iff (hJ t ht)).mpr (add_left_cancel heq).symm
  calc
    _ ≤ candidates.card := Finset.card_le_card hsub
    _ ≤ (J ×ˢ J).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, sq]

/-- This is the error before division by the original number of divisors. -/
def errorSum (J D : Finset K) (i : K) (θ : ℝ) (a : K → ℝ) (M : Finset K) : ℝ :=
  ∑ d ∈ D, a d * fluct θ (sites J i d) M

theorem unbiased (a : K → ℝ) (hV : ∀ d ∈ D, sites J i d ⊆ V) (hθ : 0 < θ) :
    ∑ M ∈ V.powerset, mass V θ M * errorSum J D i θ a M = 0 := by
  simp only [errorSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  simp_rw [mul_left_comm (mass V θ _) (a d)]
  rw [← Finset.mul_sum, mean_zero (hV d hd) hθ, mul_zero]

private theorem covariance_bound (hθ : 0 < θ) (h1 : θ ≤ 1) (k r : ℕ) (hr : r ≤ k)
    (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    x * y * (1 / θ ^ r - 1) ≤ 1 / θ ^ k := by
  have hp : 0 < θ ^ r := pow_pos hθ _
  have hl : 0 ≤ 1 / θ ^ r - 1 := by
    rw [sub_nonneg, le_div_iff₀ hp, one_mul]
    exact pow_le_one₀ hθ.le h1
  have hc : x * y ≤ 1 := by
    calc
      _ ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  calc
    _ ≤ 1 * (1 / θ ^ r - 1) := mul_le_mul_of_nonneg_right hc hl
    _ ≤ 1 / θ ^ r := by rw [one_mul]; exact sub_le_self _ zero_le_one
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos hθ _) (pow_le_pow_of_le_one hθ.le h1 hr)

private theorem row_bound (hJ : ∀ s ∈ J, s ≠ 0) (hθ : 0 < θ) (h1 : θ ≤ 1)
    (a : K → ℝ) (ha : ∀ d ∈ D, |a d| ≤ 1) (i : K) (hd : d ∈ D) :
    (∑ e ∈ D, a d * a e * (1 / θ ^ (sites J i d ∩ sites J i e).card - 1)) ≤
      (J.card : ℝ) ^ 2 / θ ^ J.card := by
  let E := D.filter (fun e => ¬ Disjoint (sites J i d) (sites J i e))
  calc
    _ = ∑ e ∈ E, a d * a e * (1 / θ ^ (sites J i d ∩ sites J i e).card - 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hn => ?_
      have hde : Disjoint (sites J i d) (sites J i e) := by
        by_contra h
        exact hn (Finset.mem_filter.mpr ⟨he, h⟩)
      simp [Finset.disjoint_iff_inter_eq_empty.mp hde]
    _ ≤ ∑ _e ∈ E, 1 / θ ^ J.card := by
      refine Finset.sum_le_sum fun e he => ?_
      refine covariance_bound hθ h1 _ _ ?_ _ _ (ha d hd) (ha e (Finset.mem_filter.mp he).1)
      exact (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
    _ = (E.card : ℝ) / θ ^ J.card := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_pos hθ _).le
      exact_mod_cast overlap_card hJ D i d

/-- Each summand has magnitude at most one.  The double sum over pairs of
divisors collapses to the pairs whose site sets intersect. -/
theorem variance_sum (hJ : ∀ s ∈ J, s ≠ 0) (hV : ∀ d ∈ D, sites J i d ⊆ V)
    (hθ : 0 < θ) (h1 : θ ≤ 1) (a : K → ℝ) (ha : ∀ d ∈ D, |a d| ≤ 1) :
    (∑ M ∈ V.powerset, mass V θ M * errorSum J D i θ a M ^ 2) ≤
      (D.card : ℝ) * ((J.card : ℝ) ^ 2 / θ ^ J.card) := by
  have hex (M : Finset K) :
      mass V θ M * errorSum J D i θ a M ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, a d * a e *
        (mass V θ M * (fluct θ (sites J i d) M * fluct θ (sites J i e) M)) := by
    unfold errorSum
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp only [hex]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _d ∈ D, (J.card : ℝ) ^ 2 / θ ^ J.card := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) (row_bound hJ hθ h1 a ha i hd)
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.mul_sum, covariance (hV d hd) (hV e he) hθ]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Variance for the truncated average.  w counts all original divisors
before deletion and U is the lower threshold on the support. -/
theorem variance_average (hJ : ∀ s ∈ J, s ≠ 0) (hV : ∀ d ∈ D, sites J i d ⊆ V)
    (hθ : 0 < θ) (h1 : θ ≤ 1) (a : K → ℝ) (ha : ∀ d ∈ D, |a d| ≤ 1)
    {w U : ℝ} (hD : D.card ≤ w) (hU : 0 < U) (hw : U ≤ w) :
    (∑ M ∈ V.powerset, mass V θ M * (errorSum J D i θ a M / w) ^ 2) ≤
      (J.card : ℝ) ^ 2 / (U * θ ^ J.card) := by
  have hw' := hU.trans_le hw
  have hq : 0 ≤ (J.card : ℝ) ^ 2 / θ ^ J.card := by positivity
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  calc
    _ ≤ (w * ((J.card : ℝ) ^ 2 / θ ^ J.card)) / w ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg w)
      exact (variance_sum hJ hV hθ h1 a ha).trans (mul_le_mul_of_nonneg_right hD hq)
    _ = ((J.card : ℝ) ^ 2 / θ ^ J.card) / w := by field_simp
    _ ≤ ((J.card : ℝ) ^ 2 / θ ^ J.card) / U := div_le_div_of_nonneg_left hq hU hw
    _ = _ := by rw [div_div, mul_comm (θ ^ J.card) U]

/-- The truncated average retains the original denominator. -/
def truncated (D : Finset K) (a : K → ℝ) (w : ℝ) : ℝ :=
  (∑ d ∈ D, a d) / w

/-- The sampled average uses a common reciprocal probability for the rows. -/
def estimate (J D : Finset K) (i : K) (θ : ℝ) (a : K → ℝ) (w : ℝ) (M : Finset K) : ℝ :=
  (∑ d ∈ D, a d * (keep (sites J i d) M / θ ^ J.card)) / w

theorem estimate_eq (hd : ∀ d ∈ D, d ≠ 0) (J : Finset K) (i : K) (θ : ℝ)
    (a : K → ℝ) (w : ℝ) (M : Finset K) :
    estimate J D i θ a w M = truncated D a w + errorSum J D i θ a M / w := by
  unfold estimate truncated errorSum
  rw [← add_div, ← Finset.sum_add_distrib]
  apply congrArg (· / w)
  refine Finset.sum_congr rfl fun d h => ?_
  rw [fluct, card_sites J i (hd d h)]
  ring

theorem estimate_unbiased (hd : ∀ d ∈ D, d ≠ 0) (hV : ∀ d ∈ D, sites J i d ⊆ V)
    (hθ : 0 < θ) (a : K → ℝ) (w : ℝ) :
    (∑ M ∈ V.powerset, mass V θ M * estimate J D i θ a w M) = truncated D a w := by
  simp only [estimate_eq hd, mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, total_mass, unbiased a hV hθ, one_mul,
    zero_div, add_zero]

omit [DecidableEq K] [Field K] in
theorem truncated_bound (a : K → ℝ) (ha : ∀ d ∈ D, |a d| ≤ 1) {w : ℝ}
    (hD : D.card ≤ w) (hw : 0 < w) : |truncated D a w| ≤ 1 := by
  rw [truncated, abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
  calc
    _ ≤ ∑ d ∈ D, |a d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, (1 : ℝ) := Finset.sum_le_sum ha
    _ ≤ w := by simpa using hD

/-- One mask for all supported positions, with arbitrary nonnegative weights.
No independence between errors at different positions is required. -/
theorem weighted_mask (I : Finset K) (D : K → Finset K) (a : K → K → ℝ) (w ρ : K → ℝ)
    (hJ : ∀ s ∈ J, s ≠ 0) (hV : ∀ i ∈ I, ∀ d ∈ D i, sites J i d ⊆ V)
    (hd : ∀ i ∈ I, ∀ d ∈ D i, d ≠ 0) (ha : ∀ i ∈ I, ∀ d ∈ D i, |a i d| ≤ 1)
    (hθ : 0 < θ) (h1 : θ ≤ 1) {U S E : ℝ} (hU : 0 < U) (hs : 0 < S) (he : 0 < E)
    (hD : ∀ i ∈ I, (D i).card ≤ w i) (hw : ∀ i ∈ I, U ≤ w i) (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (hsize : V.card * θ ≤ S)
    (hE : (∑ i ∈ I, ρ i) * ((J.card : ℝ) ^ 2 / (U * θ ^ J.card)) ≤ E) :
    ∃ M ⊆ V, (M.card : ℝ) ≤ 2 * S ∧
      (∑ i ∈ I, ρ i * (clip (estimate J (D i) i θ (a i) (w i) M) -
        truncated (D i) (a i) (w i)) ^ 2) ≤ 2 * E := by
  let cost (M : Finset K) :=
     ∑ i ∈ I, ρ i * (clip (estimate J (D i) i θ (a i) (w i) M) -
       truncated (D i) (a i) (w i)) ^ 2
  apply select_mask hθ.le h1 hs he hsize cost
  · intro M
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hρ i hi) (sq_nonneg _)
  refine le_trans ?_ hE
  simp only [cost, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (variance_average hJ (hV i hi) hθ h1 (a i) (ha i hi) (hD i hi) hU (hw i hi)) (hρ i hi))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [estimate_eq (hd i hi), mul_left_comm (mass V θ M) (ρ i)]
  apply mul_le_mul_of_nonneg_left _ (hρ i hi)
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hθ.le h1 V M)
  exact clip_error (truncated_bound (a i) (ha i hi) (hD i hi) (hU.trans_le (hw i hi))) _

end SarnakK.Sampling
