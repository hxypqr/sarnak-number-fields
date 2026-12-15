module

public import Mathlib

/-!
# Finite-level amplification

The last increase argument of the short-box proof, following Vojdanovski,
Section A.18. A predicate on levels and scores records the tests affordable
at the next budget. The raising lemma and the transfer identities supply
the data in `StepData`. The choice of direction and the gain are proved here.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Amplification

def gain (t q : ℝ) : ℝ := t ^ 2 * q ^ 2 / 100

def ratio (t q : ℝ) (j : ℕ) : ℝ := q * (1 - 2 * t) ^ (j - 1)

theorem ratio_lower {t q : ℝ} {j J : ℕ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (hq : 0 < q) (hJ : 4 * (J : ℝ) * t ≤ 1) (hj : j ≤ J) :
    q / 2 ≤ ratio t q j := by
  have hb (m : ℕ) : 1 - 2 * t * (m : ℝ) ≤ (1 - 2 * t) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      nlinarith only [show 0 ≤ t ^ 2 * (k : ℝ) by positivity]
  have hj' : ((j - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Nat.sub_le j 1).trans hj
  have hs : 1 / 2 ≤ (1 - 2 * t) ^ (j - 1) := by
    refine le_trans ?_ (hb (j - 1))
    nlinarith only [hJ, mul_le_mul_of_nonneg_left hj' ht.le]
  unfold ratio
  linarith only [mul_le_mul_of_nonneg_left hs hq.le]

/-- At level j the test A has norm at most one and normalized score s.
Write v for the norm of U A, u for the norm of C, p for the real part of
the pairing of A with U C and k for the squared norm of U C. The number
w is the real part of the pairing of Fⱼ with U C divided by Dⱼ.
The three operations rescale by an arbitrary divisor r at least q/3,
so their cost is controlled by a fixed multiple of 1/q. -/
structure StepData (F : ℕ → ℝ → Prop) (j : ℕ) (s t q d : ℝ) where
  v : ℝ
  u : ℝ
  p : ℝ
  k : ℝ
  w : ℝ
  ε : ℝ
  hv : 0 ≤ v
  he : 0 ≤ ε
  small : 100 * ε ≤ t * q
  raising : |u ^ 2 - v ^ 2| + |p - v ^ 2| + max 0 (k - v ^ 2) ≤ ε ^ 2
  cauchy : 2 * p ≤ 1 + k
  lower : ∀ r : ℝ, q / 3 ≤ r → v ≤ r → F (j - 1) (d * s / r)
  upper : ∀ r : ℝ, q / 3 ≤ r → u ≤ r → F (j + 1) (w / (r * ((1 - 2 * t) * d)))
  subtract : ∀ r : ℝ, q / 3 ≤ r → 1 - 2 * t * p + t ^ 2 * k ≤ r ^ 2 →
    F j ((s - t * w) / r)

private theorem gain_small {t q : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (hq : 0 < q) (hq' : q ≤ 1) : gain t q ≤ t / 100 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  unfold gain
  nlinarith only [mul_le_mul_of_nonneg_left hq2 (sq_nonneg t), ht, ht',
    mul_le_mul_of_nonneg_left ht' ht.le]

private theorem coefficient {t g : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (hg : 0 ≤ g) (hg' : g ≤ t / 100) :
    (1 + g) ^ 2 * (1 - 2 * t) * (1 + t / 10) ≤ 1 - 3 * t / 2 := by
  have h1 : (1 + g) ^ 2 ≤ 1 + t / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left (show g ≤ 1 by linarith) hg]
  have h2 : (1 + g) ^ 2 * (1 - 2 * t) ≤ 1 - 7 * t / 4 := by
    have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - 2 * t by linarith)
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + t / 10)) ?_
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Either lower one level, raise one level, or subtract on the same
level. Each admissible direction used by this proof grows the score. -/
theorem one_step {F : ℕ → ℝ → Prop} {j : ℕ} {s t q d : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1)
    (hd : q / 2 ≤ d) (hs : 0 < s) (D : StepData F j s t q d) :
    ∃ j' s', F j' s' ∧ (1 + gain t q) * s ≤ s' ∧ j - 1 ≤ j' ∧ j' ≤ j + 1 := by
  let g := gain t q
  have hg : 0 ≤ g := by unfold g gain; positivity
  have hg' : g ≤ t / 100 := gain_small ht ht' hq hq'
  have hd' : 0 < d := by linarith
  have hdiv : q / 3 ≤ d / (1 + g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show g ≤ 1 / 2 by linarith) hq.le]
  by_cases hdown : D.v ≤ d / (1 + g)
  · refine ⟨j - 1, _, D.lower _ hdiv hdown, ?_, le_rfl, by omega⟩
    change (1 + g) * s ≤ d * s / (d / (1 + g))
    apply le_of_eq
    field_simp
  have hv : 0 ≤ D.v := D.hv
  have hvq : q / 3 ≤ D.v := hdiv.trans (le_of_not_ge hdown)
  have hv' : 0 < D.v := by linarith
  have he : 0 ≤ D.ε := D.he
  have hes : 100 * D.ε ≤ t * q := D.small
  have hε : D.ε ≤ t / 10 * D.v := by
    linarith only [he, hes, mul_le_mul_of_nonneg_left hvq ht.le]
  have hu : D.u ^ 2 - D.v ^ 2 ≤ D.ε ^ 2 := by
    linarith only [D.raising, le_abs_self (D.u ^ 2 - D.v ^ 2),
      abs_nonneg (D.p - D.v ^ 2), le_max_left 0 (D.k - D.v ^ 2)]
  have hu' : D.u ≤ D.v + D.ε := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (add_nonneg hv he) h
    linarith only [hsq, hu, mul_nonneg hv he]
  have hbase : 0 < 1 - 2 * t := by linarith
  have hr : 0 < (D.v + D.ε) * ((1 - 2 * t) * d) := by positivity
  by_cases hup : (1 + g) * s ≤ D.w / ((D.v + D.ε) * ((1 - 2 * t) * d))
  · exact ⟨j + 1, _, D.upper _ (by linarith) hu', hup, by omega, le_rfl⟩
  have hw : D.w ≤ (1 - 3 * t / 2) * D.v ^ 2 * s := by
    have h₁ : d ≤ (1 + g) * D.v := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < 1 + g)).mp (le_of_not_ge hdown)
    have h₂ : D.v + D.ε ≤ (1 + t / 10) * D.v := by linarith only [hε]
    calc
      D.w ≤ (1 + g) * s * ((D.v + D.ε) * ((1 - 2 * t) * d)) :=
        (div_le_iff₀ hr).mp (le_of_not_ge hup)
      _ ≤ (1 + g) * s * (((1 + t / 10) * D.v) * ((1 - 2 * t) * ((1 + g) * D.v))) := by
        gcongr
      _ = (1 + g) ^ 2 * (1 - 2 * t) * (1 + t / 10) * D.v ^ 2 * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coefficient ht ht' hg hg') (sq_nonneg _)) hs.le
  have hp : D.v ^ 2 - D.ε ^ 2 ≤ D.p := by
    linarith only [D.raising, abs_nonneg (D.u ^ 2 - D.v ^ 2),
      neg_le_abs (D.p - D.v ^ 2), le_max_left 0 (D.k - D.v ^ 2)]
  have hk : D.k ≤ D.v ^ 2 + D.ε ^ 2 := by
    linarith only [D.raising, abs_nonneg (D.u ^ 2 - D.v ^ 2),
      abs_nonneg (D.p - D.v ^ 2), le_max_right 0 (D.k - D.v ^ 2)]
  have he' : D.ε ≤ 1 / 10 := by linarith [mul_le_of_le_one_right ht.le hq']
  have hv2 : D.v ^ 2 ≤ 2 := by
    nlinarith only [D.cauchy, hp, hk, he', he, mul_self_le_mul_self he he']
  let r := 1 - t * (1 - t) * D.v ^ 2
  have hr₀ : 1 / 2 ≤ r := by
    have h : t * (1 - t) ≤ 1 / 8 := by nlinarith
    unfold r
    linarith only [mul_le_mul h hv2 (sq_nonneg _) (by norm_num)]
  have hr₁ : r ≤ 1 := by
    unfold r
    exact sub_le_self _ (mul_nonneg (mul_nonneg ht.le (by linarith)) (sq_nonneg _))
  have hnorm : 1 - 2 * t * D.p + t ^ 2 * D.k ≤ r ^ 2 := by
    have hE : D.ε ^ 2 ≤ t ^ 2 * D.v ^ 2 := by
      have h : D.ε ≤ t * D.v := by linarith only [he, hε]
      rw [← mul_pow]
      exact pow_le_pow_left₀ he h 2
    calc
      _ ≤ 1 - (2 * t - t ^ 2) * D.v ^ 2 + (2 * t + t ^ 2) * D.ε ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * t by positivity),
          mul_le_mul_of_nonneg_left hk (sq_nonneg t)]
      _ ≤ 1 - (2 * t - t ^ 2) * D.v ^ 2 + t ^ 2 * D.v ^ 2 := by
        have hm : 2 * t + t ^ 2 ≤ 1 := by
          linarith only [ht', mul_self_le_mul_self ht.le ht']
        exact add_le_add le_rfl ((mul_le_of_le_one_left (sq_nonneg _) hm).trans hE)
      _ ≤ r ^ 2 := by
        unfold r
        nlinarith only [sq_nonneg (t * (1 - t) * D.v ^ 2)]
  have hgv : g ≤ t ^ 2 * D.v ^ 2 / 2 := by
    have hqv : q ≤ 3 * D.v := by linarith
    unfold g gain
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqv 2) (sq_nonneg t),
      show 0 ≤ t ^ 2 * D.v ^ 2 by positivity]
  refine ⟨j, _, D.subtract r (by linarith) hnorm, ?_, by omega, by omega⟩
  rw [le_div_iff₀ (show 0 < r by linarith)]
  calc
    (1 + g) * s * r = s * (r + g * r) := by ring
    _ ≤ s * (r + t ^ 2 * D.v ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((mul_le_of_le_one_right hg hr₁).trans hgv)) hs.le
    _ = s - t * ((1 - 3 * t / 2) * D.v ^ 2 * s) := by unfold r; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hw ht.le]

/-- Finite-budget contradiction. F n j s means that some test with the
n-th budget at level j realizes score s. The hypotheses at the endpoints
and in the interior are separate, as in the transfer argument. -/
theorem finite_obstruction {F : ℕ → ℕ → ℝ → Prop} {N J j₀ : ℕ} {t q S B : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (hq : 0 < q) (hq' : q ≤ 1)
    (hJ : 4 * (J : ℝ) * t ≤ 1) (hS : 0 < S) (init : F 0 j₀ S)
    (ends : ∀ n ≤ N, ∀ j s, F n j s → j = 0 ∨ J ≤ j → s < S)
    (bound : ∀ j s, 0 < j → j < J → F N j s → s ≤ B)
    (step : ∀ n < N, ∀ j s, 0 < j → j < J → F n j s → S ≤ s →
      Nonempty (StepData (F (n + 1)) j s t q (ratio t q j)))
    (big : B < (1 + gain t q) ^ N * S) : False := by
  have hg : 0 ≤ gain t q := by unfold gain; positivity
  have grow (n : ℕ) (hn : n ≤ N) :
      ∃ j s, F n j s ∧ S ≤ s ∧ (1 + gain t q) ^ n * S ≤ s := by
    induction n with
    | zero => exact ⟨j₀, S, init, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨j, s, hf, hs, hlin⟩ := ih (by omega)
      have hnot : ¬(j = 0 ∨ J ≤ j) := fun h => (ends n (by omega) j s hf h).not_ge hs
      have hj : j < J := by omega
      obtain ⟨D⟩ := step n hn j s (by omega) hj hf hs
      obtain ⟨j', s', hf', hs', _, _⟩ := one_step ht ht' hq hq'
        (ratio_lower ht ht' hq hJ hj.le) (hS.trans_le hs) D
      refine ⟨j', s', hf', ?_, ?_⟩
      · exact hs.trans ((le_mul_of_one_le_left (hS.le.trans hs) (by linarith)).trans hs')
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans hs'
  obtain ⟨j, s, hf, hs, hlin⟩ := grow N le_rfl
  have hnot : ¬(j = 0 ∨ J ≤ j) := fun h => (ends N le_rfl j s hf h).not_ge hs
  exact big.not_ge (hlin.trans (bound j s (by omega) (by omega) hf))

/-- The manuscript takes N equal to the ceiling of δ⁻⁵ and q equal to δ².
The estimate only requires the corresponding lower bound on N. -/
theorem exponential_gain {δ t : ℝ} {N : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hN : 1 ≤ (N : ℝ) * δ ^ 5) :
    Real.exp (t ^ 2 / (200 * δ)) ≤ (1 + gain t (δ ^ 2)) ^ N := by
  let g := gain t (δ ^ 2)
  have hg : 0 ≤ g := by unfold g gain; positivity
  have hg' : g ≤ 1 := by
    have hh := gain_small ht ht' (sq_pos_of_pos hδ) (by nlinarith)
    change g ≤ t / 100 at hh
    linarith
  have h₁ : Real.exp (g / 2) ≤ 1 + g := by
    have h₂ := Real.add_one_le_exp (-(g / 2))
    rw [Real.exp_neg] at h₂
    have h₃ : 1 ≤ (1 + g) * (Real.exp (g / 2))⁻¹ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      nlinarith [mul_le_of_le_one_right hg hg']
    rw [← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at h₃
    exact h₃
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h₁ N)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  unfold g gain
  linarith only [mul_le_mul_of_nonneg_left hN (sq_nonneg t)]

/-- A concrete threshold against every fixed polynomial upper bound.
For the interior estimate in the manuscript one can take k = 2J. -/
theorem beats_polynomial {δ t C : ℝ} {N k : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hN : 1 ≤ (N : ℝ) * δ ^ 5)
    (hsmall : C * δ < (t ^ 2 / (200 * ((k : ℝ) + 1))) ^ (k + 1)) :
    C / δ ^ k < (1 + gain t (δ ^ 2)) ^ N := by
  let a := t ^ 2 / (200 * ((k : ℝ) + 1))
  have ha : 0 < a := by unfold a; positivity
  have he : a / δ ≤ Real.exp (a / δ) := by
    linarith only [Real.add_one_le_exp (a / δ)]
  calc
    C / δ ^ k = C * δ / δ ^ (k + 1) := by rw [pow_succ]; field_simp
    _ < (a / δ) ^ (k + 1) := by
      rw [div_pow]
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr hsmall
    _ ≤ Real.exp (a / δ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) he _
    _ = Real.exp (t ^ 2 / (200 * δ)) := by
      rw [← Real.exp_nat_mul, Nat.cast_succ]
      congr 1
      unfold a
      field_simp
    _ ≤ _ := exponential_gain ht ht' hδ hδ' hN

theorem polynomial_obstruction {F : ℕ → ℕ → ℝ → Prop} {N J j₀ k : ℕ} {t δ S C : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hJ : 4 * (J : ℝ) * t ≤ 1) (hN : 1 ≤ (N : ℝ) * δ ^ 5)
    (hsmall : C * δ < (t ^ 2 / (200 * ((k : ℝ) + 1))) ^ (k + 1))
    (hS : 1 ≤ S) (init : F 0 j₀ S)
    (ends : ∀ n ≤ N, ∀ j s, F n j s → j = 0 ∨ J ≤ j → s < S)
    (bound : ∀ j s, 0 < j → j < J → F N j s → s ≤ C / δ ^ k)
    (step : ∀ n < N, ∀ j s, 0 < j → j < J → F n j s → S ≤ s →
      Nonempty (StepData (F (n + 1)) j s t (δ ^ 2) (ratio t (δ ^ 2) j))) : False := by
  refine finite_obstruction ht ht' (sq_pos_of_pos hδ) (by nlinarith) hJ (by linarith)
    init ends bound step ?_
  refine (beats_polynomial ht ht' hδ hδ' hN hsmall).trans_le ?_
  exact le_mul_of_one_le_right (by unfold gain; positivity) hS

end SarnakK.Amplification
