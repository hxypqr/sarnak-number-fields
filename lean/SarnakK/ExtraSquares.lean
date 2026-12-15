module

public import SarnakK.Transfer

/-!
# Extra squarefree factors in the fixed-order recovery theorem

A squarefree indicator on its own has no accompanying Liouville weight
to kill a zero. Keeping the one fixed ideal (2) in every sufficiently
large sieve gives exact equality at zero. No transversality is required
of the extra forms, even with respect to one another.
-/

@[expose] public section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K ι κ : Type} [Field K] [NumberField K]

/-- The squarefreeness is that of the principal ideal. -/
noncomputable def squarefreeInd (x : 𝓞 K) : ℝ := |weight .mobius x|

theorem squarefreeInd_spec (x : 𝓞 K) :
    squarefreeInd x = if x ≠ 0 ∧ (principalFactors x).Nodup then 1 else 0 := by
  by_cases hx : x = 0
  · simp [squarefreeInd, hx]
  by_cases hd : (principalFactors x).Nodup <;> simp [squarefreeInd, weight, hx, hd, abs_pow]

theorem sieve_zero_eventually (K : Type) [Field K] [NumberField K] :
    ∀ᶠ P : Finset (Ideal (𝓞 K)) in atTop, sieve P 0 = 0 := by
  let J := Ideal.span ({((2 : ℕ) : 𝓞 K)} : Set (𝓞 K))
  have hJ : 1 < Ideal.absNorm J := by
    unfold J
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
    exact one_lt_pow₀ (by decide) Module.finrank_pos.ne'
  have h0 : J ≠ ⊥ := by
    intro he
    have := Ideal.absNorm_eq_zero_iff.mpr he
    omega
  have h1 : J ≠ 1 := by
    intro he
    rw [he, map_one] at hJ
    exact lt_irrefl _ hJ
  filter_upwards [eventually_ge_atTop ({J} : Finset (Ideal (𝓞 K)))] with P hp
  unfold sieve
  apply ite_eq_right
  exact fun h => h J (hp (Finset.mem_singleton_self _)) h0 h1 (Submodule.zero_mem _)

theorem squarefreeInd_eq_sieve {P : Finset (Ideal (𝓞 K))} (hP : sieve P 0 = 0)
    (x : 𝓞 K) (h : ¬largeSquare P x) : squarefreeInd x = sieve P x := by
  by_cases hx : x = 0
  · simp [hx, squarefreeInd, hP]
  have hs : 0 ≤ sieve P x := by unfold sieve; split <;> norm_num
  have hl : |weight .liouville x| = 1 := by simp [weight, hx, abs_pow]
  rw [squarefreeInd, weight_eq_mask P .mobius x h, abs_mul, hl, mul_one]
  exact abs_of_nonneg hs

variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

/-- Cancellation against every fixed periodic multiplier in a single region. -/
def CancelsPeriodic (f : 𝓞 K → ℂ) : Prop :=
  ∀ c : 𝓞 K → ℂ, PeriodicWeight c →
    Tendsto (fun R : ℝ => (∑ n ∈ region e Ω R, c n * f n) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0)

theorem insert_squarefree (hΩ : Bornology.IsBounded Ω) (f : 𝓞 K → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (h : CancelsPeriodic e Ω f) (a b : 𝓞 K) (ha : a ≠ 0) :
    CancelsPeriodic e Ω (fun n => (squarefreeInd (a*n+b) : ℂ) * f n) := by
  intro c hc
  obtain ⟨M, hM, hb⟩ := hc.bounded
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P, htail, hP⟩ := ((square_tail e Ω hΩ a b ha δ hδ).and
    (sieve_zero_eventually K)).exists
  have hmain := h _ (hc.mul (sieve_periodic P a b))
  filter_upwards [htail, Metric.tendsto_nhds.mp hmain (ε / 2) (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with R ht hsmall hR
  let F := region e Ω R
  let V := R ^ Module.finrank ℚ K
  have hV : 0 < V := pow_pos hR _
  let U := F.filter (fun n => largeSquare P (a*n+b))
  let A (n : 𝓞 K) := c n * ((squarefreeInd (a*n+b) : ℂ) * f n)
  let B (n : 𝓞 K) := c n * (sieve P (a*n+b) : ℂ) * f n
  have hzero (n : 𝓞 K) (hn : n ∈ F) (hnU : n ∉ U) : A n - B n = 0 := by
    have hh : ¬largeSquare P (a*n+b) := fun hy => hnU (Finset.mem_filter.mpr ⟨hn,hy⟩)
    simp only [A, B, squarefreeInd_eq_sieve hP _ hh, mul_assoc, sub_self]
  have hbound (n : 𝓞 K) : ‖A n - B n‖ ≤ 2 * M := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [show A n = c n * (squarefreeInd (a*n+b) : ℂ) * f n from (mul_assoc _ _ _).symm,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, squarefreeInd, abs_abs]
      exact (mul_le_of_le_one_right (by positivity) (hf n)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (abs_weight_le_one _ _)).trans (hb n))
    · unfold B
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (by positivity) (hf n)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (abs_sieve_le_one _ _)).trans (hb n))
  let X := (∑ n ∈ F, A n) / (V : ℂ)
  let Y := (∑ n ∈ F, B n) / (V : ℂ)
  have hdiff : ‖X - Y‖ ≤ ε / 2 := by
    unfold X Y
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV,
      div_le_iff₀ hV, ← Finset.sum_sub_distrib, ← Finset.sum_subset (show U ⊆ F from
        Finset.filter_subset _ _) hzero]
    calc
      _ ≤ ∑ n ∈ U, ‖A n - B n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ U, 2 * M := Finset.sum_le_sum (fun n _ => hbound n)
      _ = (U.card : ℝ) * (2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ * V * (2 * M) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by unfold δ; field_simp; ring
  rw [dist_zero_right] at hsmall ⊢
  change ‖X‖ < ε
  change ‖Y‖ < ε / 2 at hsmall
  have htri := norm_add_le (X - Y) Y
  rw [sub_add_cancel] at htri
  linarith only [htri, hdiff, hsmall]

theorem insert_squarefree_family (hΩ : Bornology.IsBounded Ω) (f : 𝓞 K → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (h : CancelsPeriodic e Ω f)
    (t : Finset κ) (u v : κ → 𝓞 K) (hu : ∀ j ∈ t, u j ≠ 0) :
    CancelsPeriodic e Ω (fun n => (∏ j ∈ t, (squarefreeInd (u j*n+v j) : ℂ)) * f n) := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, one_mul] using h
  | @insert j t hj ih =>
    simp only [Finset.prod_insert hj, mul_assoc]
    refine insert_squarefree e Ω hΩ _ (fun n => ?_)
      (ih fun l hl => hu l (Finset.mem_insert_of_mem hl)) _ _ (hu j (Finset.mem_insert_self _ _))
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (by positivity) (hf n)).trans (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun l _ => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs, squarefreeInd, abs_abs]
    exact abs_weight_le_one _ _

/-- Only the signed forms consume the order budget. The second family can
repeat forms or coincide with signed forms. -/
theorem recovery_with_extra_squares (hrec : RecoveryTarget K) (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (s : Finset ι) (hs : s.Nonempty) (hk : s.card ≤ r + 1)
    (a b : ι → 𝓞 K) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i)
    (w : ι → Weight) (t : Finset κ) (u v : κ → 𝓞 K) (hu : ∀ j ∈ t, u j ≠ 0) :
    CancelsPeriodic e Ω (fun n => (∏ j ∈ t, (squarefreeInd (u j*n+v j) : ℂ)) *
      ((∏ i ∈ s, weight (w i) (a i*n+b i) : ℝ) : ℂ)) := by
  refine insert_squarefree_family e Ω hΩ _ (fun n => ?_)
    (fun c hc => hrec e r hr hloc Ω hΩ hb s hs hk a b ha hdet c hc w) t u v hu
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_weight_le_one _ _)

end SarnakK
