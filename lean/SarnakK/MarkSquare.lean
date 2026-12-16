module

public import SarnakK.HarmonicMarkTransfer

/-!
# Variance of divisor marks from one- and two-prime counts

The error in the counting estimates is an absolute count on the given
window. On the diagonal the indicator squares to itself, so its error
is included once in the full double sum. The remaining diagonal term
is bounded by the largest coefficient times the normalized first moment.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def markHit (p n : 𝓞 K) : ℝ := if n ∈ Ideal.span {p} then 1 else 0

theorem markHit_mul_self (p n : 𝓞 K) : markHit p n * markHit p n = markHit p n := by
  unfold markHit
  split <;> simp

private def markSum (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) (n : 𝓞 K) : ℝ :=
  ∑ p ∈ Q, a p * markHit p n

private theorem markSum_lower (B Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) {E : ℝ}
    (ha : ∀ p ∈ Q, 0 ≤ a p) (hnorm : ∑ p ∈ Q, a p / ‖normN p‖ = 1)
    (hlo : ∀ p ∈ Q, (B.card : ℝ) / ‖normN p‖ - E ≤ ∑ n ∈ B, markHit p n) :
    (B.card : ℝ) - E * (∑ p ∈ Q, a p) ≤ ∑ n ∈ B, markSum Q a n := by
  calc
    _ = ∑ p ∈ Q, ((B.card : ℝ) * (a p / ‖normN p‖) - E * a p) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, mul_one]
    _ ≤ ∑ p ∈ Q, a p * (∑ n ∈ B, markHit p n) := by
      refine Finset.sum_le_sum fun p hp => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlo p hp) (ha p hp))
      exact le_of_eq (by ring)
    _ = _ := by
      unfold markSum
      rw [Finset.sum_comm (s := B)]
      simp only [Finset.mul_sum]

private theorem markSum_row (B Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) {m E : ℝ}
    (ha : ∀ p ∈ Q, 0 ≤ a p) (hm : ∀ p ∈ Q, a p ≤ m⁻¹)
    (hnorm : ∑ p ∈ Q, a p / ‖normN p‖ = 1)
    (hhi : ∀ p ∈ Q, ∑ n ∈ B, markHit p n ≤ (B.card : ℝ) / ‖normN p‖ + E)
    (hpair : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      ∑ n ∈ B, markHit p n * markHit q n ≤ (B.card : ℝ) / (‖normN p‖ * ‖normN q‖) + E)
    (p : 𝓞 K) (hp : p ∈ Q) :
    ∑ n ∈ B, markHit p n * markSum Q a n ≤
      (B.card : ℝ) / ‖normN p‖ * (1 + m⁻¹) + E * (∑ q ∈ Q, a q) := by
  let b := (B.card : ℝ) / ‖normN p‖
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  calc
    _ = ∑ q ∈ Q, a q * (∑ n ∈ B, markHit p n * markHit q n) := by
      unfold markSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := B)]
      exact Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
    _ ≤ ∑ q ∈ Q, (b * (a q / ‖normN q‖) + E * a q +
        if p = q then b * m⁻¹ else 0) := by
      refine Finset.sum_le_sum fun q hq => ?_
      by_cases he : p = q
      · subst q
        rw [if_pos rfl]
        simp only [markHit_mul_self]
        have hs := mul_le_mul_of_nonneg_left (hhi p hp) (ha p hp)
        have hdiag := mul_le_mul_of_nonneg_left (hm p hp) hb
        have hpos := mul_nonneg hb (div_nonneg (ha p hp) (norm_nonneg (normN p)))
        change a p * (∑ n ∈ B, markHit p n) ≤ b * (a p / ‖normN p‖) + E * a p + b * m⁻¹
        change a p * (∑ n ∈ B, markHit p n) ≤ a p * (b + E) at hs
        linarith only [hs,hdiag,hpos]
      · rw [if_neg he, add_zero]
        refine (mul_le_mul_of_nonneg_left (hpair p hp q hq he) (ha q hq)).trans_eq ?_
        unfold b
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hnorm, mul_one]
      have hd : (∑ q ∈ Q, if p = q then b * m⁻¹ else 0) = b * m⁻¹ := by simp [hp]
      rw [hd]
      unfold b
      ring

private theorem markSum_second (B Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) {m E : ℝ}
    (ha : ∀ p ∈ Q, 0 ≤ a p) (hm : ∀ p ∈ Q, a p ≤ m⁻¹)
    (hnorm : ∑ p ∈ Q, a p / ‖normN p‖ = 1)
    (hhi : ∀ p ∈ Q, ∑ n ∈ B, markHit p n ≤ (B.card : ℝ) / ‖normN p‖ + E)
    (hpair : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      ∑ n ∈ B, markHit p n * markHit q n ≤ (B.card : ℝ) / (‖normN p‖ * ‖normN q‖) + E) :
    ∑ n ∈ B, markSum Q a n ^ 2 ≤
      (B.card : ℝ) * (1 + m⁻¹) + E * (∑ p ∈ Q, a p) ^ 2 := by
  have hexp (n : 𝓞 K) : markSum Q a n ^ 2 =
      ∑ p ∈ Q, a p * (markHit p n * markSum Q a n) := by
    simp only [← mul_assoc, ← Finset.sum_mul, markSum, sq]
  calc
    _ = ∑ p ∈ Q, a p * (∑ n ∈ B, markHit p n * markSum Q a n) := by
      simp only [hexp, Finset.mul_sum]
      rw [Finset.sum_comm (s := B)]
    _ ≤ ∑ p ∈ Q, ((B.card : ℝ) * (1 + m⁻¹) * (a p / ‖normN p‖) +
        (E * (∑ q ∈ Q, a q)) * a p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := markSum_row B Q a ha hm hnorm hhi hpair p hp
      exact (mul_le_mul_of_nonneg_left h (ha p hp)).trans_eq (by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, mul_one]
      ring

private theorem markSum_error (Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) (n : 𝓞 K) :
    ‖weightedMark Q a n - 1‖ ^ 2 = markSum Q a n ^ 2 - 2 * markSum Q a n + 1 := by
  have hm : weightedMark Q a n = (markSum Q a n : ℂ) := by
    unfold weightedMark markSum
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : n ∈ Ideal.span {p} <;> simp [markHit, h]
  rw [hm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The single-prime and distinct-pair counts have a common absolute
error bound. The normalization uses the predicted divisibility
densities. -/
theorem weightedMark_square (B Q : Finset (𝓞 K)) (a : 𝓞 K → ℝ) {m E : ℝ}
    (hE : 0 ≤ E) (ha : ∀ p ∈ Q, 0 ≤ a p) (hm : ∀ p ∈ Q, a p ≤ m⁻¹)
    (hnorm : ∑ p ∈ Q, a p / ‖normN p‖ = 1)
    (hlo : ∀ p ∈ Q, (B.card : ℝ) / ‖normN p‖ - E ≤ ∑ n ∈ B, markHit p n)
    (hhi : ∀ p ∈ Q, ∑ n ∈ B, markHit p n ≤ (B.card : ℝ) / ‖normN p‖ + E)
    (hpair : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      ∑ n ∈ B, markHit p n * markHit q n ≤ (B.card : ℝ) / (‖normN p‖ * ‖normN q‖) + E) :
    ∑ n ∈ B, ‖weightedMark Q a n - 1‖ ^ 2 ≤
      (B.card : ℝ) * m⁻¹ + E * (2 * (∑ p ∈ Q, a p) + (∑ p ∈ Q, a p) ^ 2) := by
  have hl := markSum_lower B Q a ha hnorm hlo
  have hu := markSum_second B Q a ha hm hnorm hhi hpair
  simp only [markSum_error, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith only [hl, hu, hE]

theorem orderedMass_one_eq_weightedMark (Q : Finset (𝓞 K)) :
    orderedMass Q 1 = weightedMark Q (fun _ => (realMass Q)⁻¹) := by
  funext n
  simp only [orderedMass, weightedMark, Ideal.mem_span_singleton, Complex.ofReal_inv,
    realMass_cast, one_div]

/-- The first ordered prime level has constant coefficient equal to the
inverse reciprocal mass. The count error includes all ordered pairs. -/
theorem orderedMass_square (B Q : Finset (𝓞 K)) {E : ℝ}
    (hE : 0 ≤ E) (hm : 0 < realMass Q)
    (hlo : ∀ p ∈ Q, (B.card : ℝ) / ‖normN p‖ - E ≤ ∑ n ∈ B, markHit p n)
    (hhi : ∀ p ∈ Q, ∑ n ∈ B, markHit p n ≤ (B.card : ℝ) / ‖normN p‖ + E)
    (hpair : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      ∑ n ∈ B, markHit p n * markHit q n ≤ (B.card : ℝ) / (‖normN p‖ * ‖normN q‖) + E) :
    ∑ n ∈ B, ‖orderedMass Q 1 n - 1‖ ^ 2 ≤
      (B.card : ℝ) * (realMass Q)⁻¹ +
        E * (2 * ((Q.card : ℝ) * (realMass Q)⁻¹) + ((Q.card : ℝ) * (realMass Q)⁻¹) ^ 2) := by
  have hn : ∑ p ∈ Q, (realMass Q)⁻¹ / ‖normN p‖ = 1 := by
    calc
      _ = (realMass Q)⁻¹ * (∑ p ∈ Q, 1 / ‖normN p‖) := by
        rw [Finset.mul_sum]
        simp only [← mul_div_assoc, mul_one]
      _ = _ := inv_mul_cancel₀ hm.ne'
  have h := weightedMark_square B Q (fun _ => (realMass Q)⁻¹) (m := realMass Q) hE
    (fun _ _ => (inv_pos.mpr hm).le) (fun _ _ => le_rfl) hn hlo hhi hpair
  rw [orderedMass_one_eq_weightedMark]
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

end SarnakK.PrimeTransfer
