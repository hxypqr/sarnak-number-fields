module

public import SarnakK.Diagonal

/-!
# Order of the limits in prime replacement

The model bound C can be arbitrarily large once the sieve cutoff is fixed.
No rate of decay for the dictionary words in terms of that cutoff is used.
The sampling law is allowed to change at each scale.
-/

@[expose] public section
namespace SarnakK
open Filter MeasureTheory Topology

theorem averaged_replacement_limit {α : Type} {l : Filter α}
    {Y : α → Type} [∀ n, MeasurableSpace (Y n)]
    (μ : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Y n → ℂ) (U : ∀ n, Y n → ℝ)
    (hZ : ∀ᶠ n in l, Integrable (Z n) (μ n))
    (hU : ∀ᶠ n in l, Integrable (U n) (μ n))
    (hword : Tendsto (fun n => ∫ y, U n y ∂μ n) l (𝓝 0))
    (D : ℕ → ℝ → ℝ) (hD : RegularLocal D)
    {r : α → ℝ} (hr : Tendsto r l atTop) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ w : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ᵐ y ∂μ n,
      ‖Z n y‖ ^ 2 ≤ L * (D w (r n) + C * U n y)) :
    Tendsto (fun n => ∫ y, ‖Z n y‖ ∂μ n) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε ^ 2 / (4 * L)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨w, hw⟩ := (hD d hd).exists
  obtain ⟨C, hC, hc⟩ := hbound w
  have ht := (tendsto_order.mp hword).2 (d / C) (by positivity)
  filter_upwards [hZ, hU, hc, ht, hr.eventually hw] with n hz hu hsq hsmall hdisc
  let a := D w (r n)
  have hh : ∀ᵐ y ∂μ n, ε * ‖Z n y‖ ≤ L * (a + C * U n y) + ε ^ 2 / 4 := by
    filter_upwards [hsq] with y hy
    change ‖Z n y‖ ^ 2 ≤ L * (a + C * U n y) at hy
    nlinarith only [hy, sq_nonneg (‖Z n y‖ - ε / 2)]
  have ha := integrable_const (μ := μ n) a
  have hb := (ha.add (hu.const_mul C)).const_mul L
  have hi := integral_mono_ae (hz.norm.const_mul ε)
    (hb.add (integrable_const (μ := μ n) (ε ^ 2 / 4))) hh
  change (∫ y, ε * ‖Z n y‖ ∂μ n) ≤ ∫ y, L * (a + C * U n y) + ε ^ 2 / 4 ∂μ n at hi
  have hb' : Integrable (fun y => L * (a + C * U n y)) (μ n) := hb
  rw [integral_const_mul, integral_add hb' (integrable_const _), integral_const_mul,
    integral_add ha (hu.const_mul C), integral_const_mul] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  have h1 : a < d := (abs_lt.mp hdisc).2
  have h2 : C * (∫ y, U n y ∂μ n) < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hsmall
  have he : L * (d + d) = ε ^ 2 / 2 := by unfold d; field_simp; ring
  have h3 := mul_lt_mul_of_pos_left (add_lt_add h1 h2) hL
  rw [he] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  apply lt_of_mul_lt_mul_left _ hε.le
  nlinarith only [hi, h3, sq_pos_of_pos hε]

end SarnakK
