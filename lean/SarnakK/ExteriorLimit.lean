module

public import SarnakK.ExteriorProducts

/-!
# Exterior predictors obtained by approximation

On a finite window the squared error bounds for exterior approximants imply
convergence in measure. A subsequence converges almost everywhere. Taking the
limsup of exterior-measurable representatives gives a single representative
of the predictor in the exterior field, even when that field is not complete.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorProducts
open MeasureTheory Filter
open scoped MeasureTheory Topology BigOperators Classical

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → ℝ}

/-- The squared errors must be integrable, since Lean's total integral
also vanishes for nonintegrable functions. -/
def Approx (μ : Measure Ω) (m : MeasurableSpace Ω) (F : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Ω → ℝ, AEStronglyMeasurable[m] g μ ∧
    Integrable (fun y => (F y - g y) ^ 2) μ ∧ (∫ y, (F y - g y) ^ 2 ∂μ) ≤ ε

variable [IsFiniteMeasure μ]

theorem visible_of_approx {m : MeasurableSpace Ω} (h : @Approx Ω mΩ μ m F) : AEStronglyMeasurable[m] F μ := by
  let _ : MeasurableSpace Ω := mΩ
  choose g hg hi he using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hconv : TendstoInMeasure μ g atTop F := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    have hd : 0 < δ ^ 2 := by positivity
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / δ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (δ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => measureReal_nonneg) ?_
    intro n
    have hs : {y | δ ≤ ‖g n y - F y‖} ⊆ {y | δ ^ 2 ≤ (F y - g n y) ^ 2} := by
      intro y hy
      change δ ≤ ‖g n y - F y‖ at hy
      rw [norm_sub_rev, Real.norm_eq_abs] at hy
      simpa only [Set.mem_ofPred_eq, sq_abs] using pow_le_pow_left₀ hδ.le hy 2
    refine (measureReal_mono (μ := μ) hs).trans ?_
    rw [le_div_iff₀ hd, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun y => sq_nonneg (F y - g n y)) (hi n) (δ ^ 2)).trans (he n)
  obtain ⟨k, -, hk⟩ := hconv.exists_seq_tendsto_ae
  let r (n : ℕ) := (hg (k n)).mk (g (k n))
  have hr : ∀ n, Measurable[m] (r n) := fun n => (hg (k n)).measurable_mk
  have heq : ∀ᵐ y ∂μ, ∀ n, g (k n) y = r n y :=
    ae_all_iff.mpr fun n => (hg (k n)).ae_eq_mk
  refine ⟨fun y => limsup (fun n => r n y) atTop, (Measurable.limsup hr).stronglyMeasurable, ?_⟩
  filter_upwards [hk, heq] with y hy ey
  simpa only [ey] using hy.limsup_eq.symm

private theorem abs_le_one_of_condExp {m : MeasurableSpace Ω} {X : Ω → ℝ} (hm : m ≤ mΩ)
    (hi : Integrable X μ) (hx : ∀ᵐ y ∂μ, |X y| ≤ 1)
    (hc : μ[X | m] =ᵐ[μ] F) : ∀ᵐ y ∂μ, |F y| ≤ 1 := by
  let _ : MeasurableSpace Ω := mΩ
  have hl := condExp_mono (m := m) (integrable_const (-1 : ℝ)) hi
    (hx.mono fun _ hy => (abs_le.mp hy).1)
  have hu := condExp_mono (m := m) hi (integrable_const (1 : ℝ))
    (hx.mono fun _ hy => (abs_le.mp hy).2)
  rw [condExp_const hm] at hl hu
  filter_upwards [hc, hl, hu] with y hy hyl hyu
  rw [← hy]
  exact abs_le.mpr ⟨hyl, hyu⟩

/-- Only off-diagonal approximations are needed. A site's own conditional
mean is already visible there, and inherits the bound on the sign. -/
theorem conditional_products_of_approx (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (M : ι → MeasurableSpace Ω) (X F : ι → Ω → ℝ)
    (hm : ∀ i ∈ s, M i ≤ mΩ)
    (hx : ∀ᵐ y ∂μ, ∀ i ∈ s, |X i y| ≤ 1)
    (hX : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → AEStronglyMeasurable[M i] (X j) μ)
    (ha : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → Approx μ (M i) (F j))
    (hi : ∀ i ∈ s, Integrable (X i) μ)
    (hc : ∀ i ∈ s, μ[X i | M i] =ᵐ[μ] F i)
    (w : Ω → ℂ) (hw : Integrable w μ)
    (hv : ∀ i ∈ s, AEStronglyMeasurable[M i] w μ) :
    (∫ y, w y * ∏ i ∈ s, (X i y : ℂ) ∂μ) =
      ∫ y, w y * ∏ i ∈ s, (F i y : ℂ) ∂μ := by
  refine conditional_products μ s M X F hm hx ?_ hX ?_ hi hc w hw hv
  · have hb : ∀ᵐ y ∂μ, ∀ i : s, |F i y| ≤ 1 :=
      ae_all_iff.mpr fun i => abs_le_one_of_condExp (hm i i.property)
        (hi i i.property) (hx.mono fun _ hy => hy i i.property) (hc i i.property)
    exact hb.mono fun _ hy i h => hy ⟨i, h⟩
  · intro i hi' j hj
    by_cases h : j = i
    · subst j
      exact ⟨μ[X i | M i], stronglyMeasurable_condExp, (hc i hi').symm⟩
    · exact visible_of_approx (ha i hi' j hj h)

end SarnakK.ExteriorProducts
