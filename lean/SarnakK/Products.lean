module

public import Mathlib

/-!
# Symmetric product bound on finite additive blocks

Adapted from Norm90732 with Codex, proof/SarnakBlocks.lean (Apache-2.0).
The modifications allow arbitrary finite sets of shifts and a separate
volume normalizer. We remove the empty moment before taking the limit,
so even windows of asymptotically zero density are allowed.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped Classical
variable {G : Type}

lemma product_log_bound {s : ℝ} (hs : |s| ≤ 1 / 2) :
    Real.exp (s - s ^ 2) ≤ 1 + s := by
  have hp : 0 < 1 + s := by linarith [(abs_le.mp hs).1]
  have h := Complex.norm_log_one_add_sub_self_le (z := (s : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hp.le,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have hi : (1 - |s|)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - |s|)).mpr (by linarith)
  have hl : s - s ^ 2 ≤ Real.log (1 + s) := by
    linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hi (sq_nonneg s)]
  exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)

lemma product_exp_bound (B : Finset G) (a : G → ℝ) (ha : ∀ i ∈ B, |a i| ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    Real.exp (ε / 2 * (∑ i ∈ B, a i) - ε ^ 2 / 4 * B.card) ≤
      ∏ i ∈ B, (1 + ε / 2 * a i) := by
  have hsum : ε / 2 * (∑ i ∈ B, a i) - ε ^ 2 / 4 * B.card =
      ∑ i ∈ B, (ε / 2 * a i - ε ^ 2 / 4) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i hi
  have hs : |ε / 2 * a i| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (half_pos he)]
    exact mul_le_of_le_one_right (half_pos he).le (ha i hi)
  have hs' := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  apply le_trans _ (product_log_bound (hs.trans (by linarith)))
  exact Real.exp_le_exp.mpr (by linarith)

lemma product_excess_bound (B : Finset G) (a : G → ℝ) (ha : ∀ i ∈ B, |a i| ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    max 0 (|∑ i ∈ B, a i| - ε * B.card) ≤
      (B.card : ℝ) * Real.exp (-(ε ^ 2 / 4) * B.card) *
        ((∏ i ∈ B, (1 + ε / 2 * a i)) +
          (∏ i ∈ B, (1 - ε / 2 * a i))) := by
  have hp := product_exp_bound B a ha ε he he'
  have hm := product_exp_bound B (fun i => -a i)
    (fun i hi => by rw [abs_neg]; exact ha i hi) ε he he'
  simp only [Finset.sum_neg_distrib, mul_neg, ← sub_eq_add_neg] at hm
  have hboth : Real.exp (ε / 2 * |∑ i ∈ B, a i| - ε ^ 2 / 4 * B.card) ≤
      (∏ i ∈ B, (1 + ε / 2 * a i)) +
        (∏ i ∈ B, (1 - ε / 2 * a i)) := by
    rcases le_total 0 (∑ i ∈ B, a i) with h|h
    · rw [abs_of_nonneg h]
      exact hp.trans (le_add_of_nonneg_right ((Real.exp_pos _).le.trans hm))
    · rw [abs_of_nonpos h, mul_neg]
      exact hm.trans (le_add_of_nonneg_left ((Real.exp_pos _).le.trans hp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hboth (by positivity :
    0 ≤ (B.card : ℝ) * Real.exp (-(ε ^ 2 / 4) * B.card)))
  rw [mul_assoc, ← Real.exp_add]
  apply max_le (by positivity)
  rcases le_total (|∑ i ∈ B, a i|) (ε * B.card) with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have hs : |∑ i ∈ B, a i| ≤ (B.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_card_nsmul B (fun i => |a i|) 1
      (fun i hi => ha i hi))
  refine (sub_le_self _ (by positivity : 0 ≤ ε * B.card)).trans (hs.trans ?_)
  apply le_mul_of_one_le_right (by positivity)
  apply Real.one_le_exp_iff.mpr
  linarith [mul_le_mul_of_nonneg_left h he.le]


variable [AddCommGroup G] {A : ℝ → Finset G} {W : ℝ → ℝ} {a : G → ℝ}

def EvenCorrelations (A : ℝ → Finset G) (W : ℝ → ℝ) (a : G → ℝ) : Prop :=
  ∀ s : Finset G, s.Nonempty → Even s.card →
    Tendsto (fun R : ℝ => (∑ n ∈ A R, ∏ i ∈ s, a (n + i)) / W R) atTop (𝓝 0)

noncomputable def symProd (B : Finset G) (a w : G → ℝ) (t : ℝ) (n : G) : ℝ :=
  (∏ i ∈ B, (1 + t * a (n+i) * w i)) + ∏ i ∈ B, (1 - t * a (n+i) * w i)

lemma even_product_mean (hc : EvenCorrelations A W a) (B : Finset G)
    (t : ℝ) (w : G → ℝ) :
    Tendsto (fun R => (∑ n ∈ A R, (symProd B a w t n - 2)) / W R) atTop (𝓝 0) := by
  let c (s : Finset G) := (1 + (-1 : ℝ) ^ s.card) * ∏ i ∈ s, t * w i
  let M (s : Finset G) (R : ℝ) := (∑ n ∈ A R, ∏ i ∈ s, a (n+i)) / W R
  have heach (s : Finset G) (hs : s ∈ B.powerset.erase ∅) :
      Tendsto (fun R => c s * M s R) atTop (𝓝 0) := by
    by_cases he : Even s.card
    · have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
      simpa only [M, mul_zero] using (hc s hne he).const_mul (c s)
    · simp [c, neg_one_pow_eq_ite, he]
  have hlim := tendsto_finsetSum (B.powerset.erase ∅) heach
  simp only [Finset.sum_const_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun R => ?_)
  simp only [M, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_erase_eq_sub (by simp : (∅ : Finset G) ∈ B.powerset)]
  have h0 : c ∅ * (∏ i ∈ (∅ : Finset G), a (n+i)) = 2 := by simp [c, one_add_one_eq_two]
  rw [h0]
  apply congrArg (fun x : ℝ => x - 2)
  simp only [symProd, sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [c, Finset.prod_mul_distrib]
  ring

/-- An exponential saving after fixing the block and the test word. -/
lemma concentration (hc : EvenCorrelations A W a) (ha : ∀ n, |a n| ≤ 1)
    (hW : ∀ᶠ R in atTop, 0 < W R)
    {L : ℝ} (hmass : ∀ᶠ R in atTop, ((A R).card : ℝ) ≤ L * W R)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (B : Finset G) (hcoef : 2 * L + 1 ≤ ε * Real.exp (ε ^ 2 / 8 * B.card))
    (w : G → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ∀ᶠ R in atTop,
      (∑ n ∈ A R, max 0 (|∑ i ∈ B, a (n+i) * w i| - ε * B.card)) ≤
        ε * W R * B.card / Real.exp (ε ^ 2 / 8 * B.card) := by
  let P := symProd B a w (ε / 2)
  let d := ε ^ 2 / 8
  have hlim := even_product_mean hc B (ε / 2) w
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hW, hmass] with R hmean hpos hcard
  have hsum : ∑ n ∈ A R, P n ≤ ε * Real.exp (d * B.card) * W R := by
    have h : (∑ n ∈ A R, (P n - 2)) < 1 * W R := (div_lt_iff₀ hpos).mp hmean
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    refine le_trans (b := (2 * L + 1) * W R) ?_ (mul_le_mul_of_nonneg_right hcoef hpos.le)
    linarith only [h, hcard]
  calc
    _ ≤ ∑ n ∈ A R, (B.card : ℝ) * Real.exp (-(ε ^ 2 / 4) * B.card) * P n := by
      refine Finset.sum_le_sum fun n _ => ?_
      have h (i : G) (_ : i ∈ B) : |a (n+i) * w i| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (hw i)
      simpa only [P, symProd, mul_assoc] using
        product_excess_bound B (fun i => a (n+i) * w i) h ε he he'
    _ = (B.card : ℝ) * Real.exp (-(ε ^ 2 / 4) * B.card) * ∑ n ∈ A R, P n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (B.card : ℝ) * Real.exp (-(ε ^ 2 / 4) * B.card) *
          (ε * Real.exp (d * B.card) * W R) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε * W R * B.card / Real.exp (d * B.card) := by
      have hx : Real.exp (-(ε ^ 2 / 4) * B.card) =
          (Real.exp (d * B.card) * Real.exp (d * B.card))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1
        unfold d
        ring
      rw [hx]
      field_simp

end SarnakK
