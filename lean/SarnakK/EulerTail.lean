module

public import SarnakK.LocalFactor

/-!
# Uniform Euler tails for the prime model

All indices are natural numbers, with weight one at nonprimes. The initial
product includes every prime up to the cutoff, even when it is ramified.
The tail bound uses the estimate for large primes and is uniform in the
choice of a subset of the vertices of a fixed cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.LocalFactor
open Filter Topology
open scoped Classical NumberField BigOperators

variable (K : Type) [Field K] [NumberField K] {m : ℕ}

def primeFactor (s : Finset (Finset (Fin m))) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    beta (ModRing K p) s
  else 1

def eulerTail (s : Finset (Finset (Fin m))) (w : ℕ) : ℝ :=
  ∏' n : ℕ, primeFactor K s (n + (w + 1))

private def coeff (m : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ (2 ^ m : ℕ) * ((2 ^ m : ℕ) : ℝ) ^ 2 * (Module.finrank ℚ K : ℝ) ^ 2

private lemma coeff_pos (m : ℕ) : 0 < coeff K m := by
  unfold coeff
  positivity

private lemma primeFactor_bound (s : Finset (Finset (Fin m))) {p : ℕ}
    (hlarge : 2 * Module.finrank ℚ K ≤ p) :
    |primeFactor K s p - 1| ≤ coeff K m / (p : ℝ) ^ 2 := by
  by_cases hp : p.Prime
  · have hs : s.card ≤ 2 ^ m := by
      simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ s
    have hs' : (s.card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hs
    rw [primeFactor, dite_eq_left hp]
    refine (modRing_beta_bound K hp hlarge s).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    unfold coeff
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs)
      (pow_le_pow_left₀ (by positivity) hs' 2) (sq_nonneg _) (by positivity)
  · rw [primeFactor, dite_eq_right hp, sub_self, abs_zero]
    exact div_nonneg (coeff_pos K m).le (sq_nonneg _)

/-- The small primes enter the series as a finite initial segment. -/
theorem summable_primeFactor_sub_one (s : Finset (Finset (Fin m))) :
    Summable (fun n : ℕ => primeFactor K s n - 1) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (coeff K m)
  refine Summable.of_norm_bounded_eventually_nat h ?_
  filter_upwards [eventually_ge_atTop (2 * Module.finrank ℚ K)] with n hn
  rw [Real.norm_eq_abs, ← mul_div_assoc, mul_one]
  exact primeFactor_bound K s hn

theorem multipliable_primeFactor (s : Finset (Finset (Fin m))) :
    Multipliable (primeFactor K s) := by
  simpa only [add_sub_cancel] using
    Real.multipliable_one_add_of_summable (summable_primeFactor_sub_one K s)

theorem multipliable_primeFactor_tail (s : Finset (Finset (Fin m))) (w : ℕ) :
    Multipliable (fun n : ℕ => primeFactor K s (n + (w + 1))) := by
  have h := (summable_nat_add_iff (w + 1)).mpr (summable_primeFactor_sub_one K s)
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable h

theorem prod_mul_eulerTail (s : Finset (Finset (Fin m))) (w : ℕ) :
    (∏ n ∈ Finset.range (w + 1), primeFactor K s n) * eulerTail K s w =
      ∏' n, primeFactor K s n :=
  Multipliable.prod_mul_tprod_nat_mul' (f := primeFactor K s) (k := w + 1)
    (multipliable_primeFactor_tail K s w)

/-- A telescoping bound. Once the starting point is at least 2C, all
partial products have absolute value at most two. -/
private lemma finite_tail_bound (f : ℕ → ℝ) {C w : ℝ} (hC : 0 < C) (hw : 2 * C ≤ w)
    (hf : ∀ n : ℕ, |f n - 1| ≤ C / ((n : ℝ) + w + 1) ^ 2) (N : ℕ) :
    |(∏ i ∈ Finset.range N, f i) - 1| ≤ 2 * (C / w - C / ((N : ℝ) + w)) := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  induction N with
  | zero => simp
  | succ n ih =>
    let P := ∏ i ∈ Finset.range n, f i
    have hv : 0 ≤ C / ((n : ℝ) + w) := by positivity
    have hu : 2 * (C / w) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one₀ hw']
      exact hw
    have hp : |P| ≤ 2 := by
      change |P - 1| ≤ _ at ih
      rcases abs_le.mp ih with ⟨h₁, h₂⟩
      apply abs_le.mpr
      constructor <;> linarith only [h₁, h₂, hu, hv]
    have hstep : C / ((n : ℝ) + w + 1) ^ 2 ≤
        C / ((n : ℝ) + w) - C / ((n : ℝ) + w + 1) := by
      calc
        _ ≤ C / (((n : ℝ) + w) * ((n : ℝ) + w + 1)) :=
          div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)
        _ = _ := by field_simp; ring
    rw [Finset.prod_range_succ, Nat.cast_succ, add_right_comm (n : ℝ) 1 w]
    change |P * f n - 1| ≤ _
    calc
      _ = |P * (f n - 1) + (P - 1)| := by rw [show P * f n - 1 =
          P * (f n - 1) + (P - 1) by ring]
      _ ≤ |P * (f n - 1)| + |P - 1| := abs_add_le _ _
      _ ≤ 2 * (C / ((n : ℝ) + w) - C / ((n : ℝ) + w + 1)) +
          2 * (C / w - C / ((n : ℝ) + w)) := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hp ((hf n).trans hstep) (abs_nonneg _) (by norm_num)) ih
      _ = _ := by ring

/-- A single constant works for every collection of vertices, including
the empty collection. The tail starts at w+1. -/
theorem eulerTail_rate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop, ∀ s : Finset (Finset (Fin m)),
      |eulerTail K s w - 1| ≤ C / w := by
  have hc := coeff_pos K m
  refine ⟨2 * coeff K m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * Module.finrank ℚ K),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2 * coeff K m))] with w hlarge hw
  intro s
  let f (n : ℕ) := primeFactor K s (n + (w+1))
  have hf (n : ℕ) : |f n - 1| ≤ coeff K m / ((n : ℝ) + w + 1) ^ 2 := by
    simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc] using
      primeFactor_bound K s (p := n + (w + 1)) (by omega)
  have hl : Tendsto (fun N => ∏ i ∈ Finset.range N, f i) atTop (𝓝 (eulerTail K s w)) :=
    (multipliable_primeFactor_tail K s w).tendsto_prod_tprod_nat
  refine le_of_tendsto (hl.sub_const 1).abs (Eventually.of_forall fun N => ?_)
  refine (finite_tail_bound f hc hw hf N).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

theorem eulerTail_uniform (m : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ s : Finset (Finset (Fin m)),
      |eulerTail K s w - 1| < ε := by
  obtain ⟨C, _, hc⟩ := eulerTail_rate K m
  have ht : Tendsto (fun w : ℕ => C / (w : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro ε hε
  filter_upwards [hc, ht.eventually (gt_mem_nhds hε)] with w hw hlt
  exact fun s => (hw s).trans_lt hlt

theorem eulerTail_tendsto (s : Finset (Finset (Fin m))) :
    Tendsto (eulerTail K s) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eulerTail_uniform K m ε hε] with w hw
  rw [Real.dist_eq]
  exact hw s

end SarnakK.LocalFactor
