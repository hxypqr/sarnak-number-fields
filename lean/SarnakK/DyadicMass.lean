module

public import SarnakK.HarmonicMarkTransfer
public import SarnakK.MitsuiScale

/-!
# Reciprocal prime mass on dyadic scales

A lower count at each scale and an upper bound for each principal norm
give a mass of order at least the reciprocal of the scale index. Doubling
the index interval contributes at least a fixed positive amount. Thus the
ratio of the last to the first index can be chosen before the starting
index goes to infinity.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter PrimeTransfer
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {T : ℕ → Finset (𝓞 K)}

/-- Each sufficiently large dyadic prime window is nonempty and has a
uniform reciprocal-mass lower bound. -/
theorem MitsuiLower.dyadic_mass (h : MitsuiLower T id atTop) {R : ℝ} (hR : 0 < R)
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      ‖normN p‖ ≤ R * (n : ℝ) ^ Module.finrank ℚ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      (T (2 ^ i)).Nonempty ∧ c / ((i : ℝ) + 1) ≤ realMass (T (2 ^ i)) := by
  obtain ⟨c,hc,hcount⟩ := h
  have ht : Tendsto (fun i : ℕ => (2 : ℕ) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨c / R, by positivity, ?_⟩
  filter_upwards [ht.eventually hcount, ht.eventually (eventually_gt_atTop 1)] with i hi hi'
  let n := (2 : ℕ) ^ i
  let d := Module.finrank ℚ K
  change c * (n : ℝ) ^ d / Real.log (n : ℝ) ≤ (T n).card at hi
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hi')
  have hn' := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hlog : Real.log (n : ℝ) ≤ (i : ℝ) + 1 := by
    unfold n
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have htwo : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hcard : 0 < (T n).card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hi)
  refine ⟨Finset.card_pos.mp hcard, ?_⟩
  calc
    c / R / ((i : ℝ) + 1) ≤ c / R / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hl hlog
    _ = (c * (n : ℝ) ^ d / Real.log (n : ℝ)) / (R * (n : ℝ) ^ d) := by
      field_simp <;> ring
    _ ≤ ((T n).card : ℝ) / (R * (n : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hi (by positivity)
    _ = ∑ _p ∈ T n, 1 / (R * (n : ℝ) ^ d) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ realMass (T n) := by
      unfold realMass
      refine Finset.sum_le_sum fun p hmem => ?_
      obtain ⟨hprime,hupper⟩ := hp n p hmem
      refine div_le_div_of_nonneg_left zero_le_one ?_ hupper
      rw [normN, Complex.norm_natCast]
      apply Nat.cast_pos.mpr
      rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
      exact hprime.ne_zero

private theorem dyadic_harmonic_block {a : ℕ} (ha : 0 < a) :
    (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.Ico a (2 * a), 1 / ((i : ℝ) + 1) := by
  calc
    (1 : ℝ) / 2 = ∑ _i ∈ Finset.Ico a (2 * a), 1 / (2 * (a : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * a - a = a by omega]
      field_simp <;> ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      exact_mod_cast (show i + 1 ≤ 2 * a from (Finset.mem_Ico.mp hi).2)

/-- Each doubling of the upper endpoint adds at least one half. -/
theorem dyadic_harmonic_Ico {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ i ∈ Finset.Ico a (2 ^ k * a), 1 / ((i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : a ≤ 2 ^ k * a := by
      simpa only [one_mul] using Nat.mul_le_mul_right a
        (show 1 ≤ (2 : ℕ) ^ k from Nat.succ_le_of_lt (by positivity))
    have hc : 2 ^ k * a ≤ 2 * (2 ^ k * a) := by omega
    rw [Nat.cast_succ, pow_succ', mul_assoc, ← Finset.sum_Ico_consecutive _ hb hc]
    linarith only [ih, dyadic_harmonic_block (ha.trans_le hb)]

/-- For any prescribed mass, one fixed multiplicative interval of
indices works at every sufficiently large starting index. -/
theorem MitsuiLower.dyadic_mass_interval (h : MitsuiLower T id atTop) {R : ℝ} (hR : 0 < R)
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      ‖normN p‖ ≤ R * (n : ℝ) ^ Module.finrank ℚ K) {Z : ℝ} (hZ : 0 < Z) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ a : ℕ in atTop,
      Z ≤ ∑ i ∈ Finset.Ico a (D * a), realMass (T (2 ^ i)) := by
  obtain ⟨c,hc,hterms⟩ := h.dyadic_mass hR hp
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * Z / c)
  have hk' : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨a₀,h₀⟩ := eventually_atTop.1 hterms
  refine ⟨2 ^ k, one_lt_pow₀ (by norm_num) hk'.ne', ?_⟩
  filter_upwards [eventually_ge_atTop a₀, eventually_gt_atTop (0 : ℕ)] with a ha ha'
  calc
    Z ≤ c * ((k : ℝ) / 2) := by linarith only [(div_lt_iff₀ hc).mp hk]
    _ ≤ c * (∑ i ∈ Finset.Ico a (2 ^ k * a), 1 / ((i : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (dyadic_harmonic_Ico ha' k) hc.le
    _ = ∑ i ∈ Finset.Ico a (2 ^ k * a), c / ((i : ℝ) + 1) := by
      rw [Finset.mul_sum]
      simp only [← mul_div_assoc, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i hi => (h₀ i (ha.trans (Finset.mem_Ico.mp hi).1)).2

end SarnakK
