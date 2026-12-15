module

public import Mathlib

/-!
# Exterior prediction of mixed sign moments

The exterior field at a site sees the signs at all other sites.
A separate hypothesis says that it sees every predictor, including
those at other sites. Once this has been proved, orthogonality replaces
one factor at a time without requiring the sign to be close to its mean.

The induction follows Chowla.Law.Fit.weighted_products in
Vlado-V/ordinary-chowla, Chowla/Law/Products.lean at eb022d3b.
Here the measure and the sites are arbitrary, the predictor is exact
and the test weight may be complex.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorProducts
open MeasureTheory Filter
open scoped MeasureTheory BigOperators Classical

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Orthogonality against integrable exterior tests at a single site. -/
def Tested (μ : Measure Ω) (m : MeasurableSpace Ω) (X F : Ω → ℝ) : Prop :=
  ∀ g : Ω → ℂ, AEStronglyMeasurable[m] g μ → Integrable g μ →
    (∫ y, g y * (X y : ℂ) ∂μ) = ∫ y, g y * (F y : ℂ) ∂μ

theorem tested_of_condExp {m : MeasurableSpace Ω} {X F : Ω → ℝ}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hX : Integrable X μ)
    (hb : ∀ᵐ y ∂μ, |X y| ≤ 1) (hF : μ[X | m] =ᵐ[μ] F) :
    @Tested Ω mΩ μ m X F := by
  let _ : MeasurableSpace Ω := mΩ
  intro g hg hi
  have hprod : Integrable (X • g) μ := by
    refine hi.norm.mono' (hX.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    filter_upwards [hb] with y hy
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  have hp := condExp_smul_of_aestronglyMeasurable_right hX hprod hg
  have he : μ[X • g | m] =ᵐ[μ] F • g := by
    filter_upwards [hp, hF] with y hy hfy
    rw [hy, Pi.smul_apply', Pi.smul_apply', hfy]
  have h : (∫ y, (X • g) y ∂μ) = ∫ y, (F • g) y ∂μ :=
    (integral_condExp (μ := μ) (f := X • g) hm).symm.trans (integral_congr_ae he)
  simpa only [Pi.smul_apply', Complex.real_smul, mul_comm] using h

private theorem visible_product {m : MeasurableSpace Ω} (s : Finset ι) (X : ι → Ω → ℝ)
    (h : ∀ i ∈ s, AEStronglyMeasurable[m] (X i) μ) :
    AEStronglyMeasurable[m] (fun y => ∏ i ∈ s, (X i y : ℂ)) μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (h i (Finset.mem_insert_self ..))).mul
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem integrable_mul {w U : Ω → ℂ} (hw : Integrable w μ)
    (hU : AEStronglyMeasurable U μ) (hb : ∀ᵐ y ∂μ, ‖U y‖ ≤ 1) :
    Integrable (fun y => w y * U y) μ := by
  refine hw.norm.mono' (hw.aestronglyMeasurable.mul hU) ?_
  filter_upwards [hb] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

/-- One replacement per site. X at i need not be measurable at i.
To replace it, the test comprises the original weight, all predictors
already used and all other signs still awaiting replacement. -/
theorem weighted_products (μ : Measure Ω) (s : Finset ι) (M : ι → MeasurableSpace Ω)
    (X F : ι → Ω → ℝ) (hm : ∀ i ∈ s, M i ≤ mΩ)
    (hx : ∀ᵐ y ∂μ, ∀ i ∈ s, |X i y| ≤ 1)
    (hf : ∀ᵐ y ∂μ, ∀ i ∈ s, |F i y| ≤ 1)
    (hX : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → AEStronglyMeasurable[M i] (X j) μ)
    (hF : ∀ i ∈ s, ∀ j ∈ s, AEStronglyMeasurable[M i] (F j) μ)
    (ho : ∀ i ∈ s, Tested μ (M i) (X i) (F i))
    (w : Ω → ℂ) (hw : Integrable w μ)
    (hv : ∀ i ∈ s, AEStronglyMeasurable[M i] w μ) :
    (∫ y, w y * ∏ i ∈ s, (X i y : ℂ) ∂μ) =
      ∫ y, w y * ∏ i ∈ s, (F i y : ℂ) ∂μ := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert i s hi ih =>
    have hii : i ∈ insert i s := Finset.mem_insert_self ..
    have hs : s ⊆ insert i s := Finset.subset_insert ..
    let U (y : Ω) := ∏ j ∈ s, (X j y : ℂ)
    have hU : AEStronglyMeasurable[M i] U μ := by
      refine visible_product s X fun j hj => hX i hii j (hs hj) ?_
      exact fun e => hi (e ▸ hj)
    have hUb : ∀ᵐ y ∂μ, ‖U y‖ ≤ 1 := by
      filter_upwards [hx] with y hy
      unfold U
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hy j (hs hj)
    let v (y : Ω) := (F i y : ℂ)
    have hh (j : ι) (hj : j ∈ insert i s) : AEStronglyMeasurable[M j] v μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (hF j hj i hii)
    have hvb : ∀ᵐ y ∂μ, ‖v y‖ ≤ 1 := by
      filter_upwards [hf] with y hy
      rw [show v y = (F i y : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs]
      exact hy i hii
    have hone := ho i hii (fun y => w y * U y) ((hv i hii).mul hU)
      (integrable_mul hw (hU.mono (hm i hii)) hUb)
    have hrest := ih (fun j hj => hm j (hs hj))
      (hx.mono fun _ h j hj => h j (hs hj)) (hf.mono fun _ h j hj => h j (hs hj))
      (fun j hj k hk => hX j (hs hj) k (hs hk))
      (fun j hj k hk => hF j (hs hj) k (hs hk))
      (fun j hj => ho j (hs hj)) (fun y => w y * v y)
      (integrable_mul hw ((hh i hii).mono (hm i hii)) hvb)
      (fun j hj => (hv j (hs hj)).mul (hh j (hs hj)))
    simp only [Finset.prod_insert hi, U, v, mul_comm, mul_left_comm, mul_assoc] at hone hrest ⊢
    exact hone.trans hrest

/-- On a finite time window the pointwise conditional means give the
one-site testing identities by the pull-out property. -/
theorem conditional_products (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (M : ι → MeasurableSpace Ω) (X F : ι → Ω → ℝ)
    (hm : ∀ i ∈ s, M i ≤ mΩ)
    (hx : ∀ᵐ y ∂μ, ∀ i ∈ s, |X i y| ≤ 1)
    (hf : ∀ᵐ y ∂μ, ∀ i ∈ s, |F i y| ≤ 1)
    (hX : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → AEStronglyMeasurable[M i] (X j) μ)
    (hF : ∀ i ∈ s, ∀ j ∈ s, AEStronglyMeasurable[M i] (F j) μ)
    (hi : ∀ i ∈ s, Integrable (X i) μ)
    (hc : ∀ i ∈ s, μ[X i | M i] =ᵐ[μ] F i)
    (w : Ω → ℂ) (hw : Integrable w μ)
    (hv : ∀ i ∈ s, AEStronglyMeasurable[M i] w μ) :
    (∫ y, w y * ∏ i ∈ s, (X i y : ℂ) ∂μ) =
      ∫ y, w y * ∏ i ∈ s, (F i y : ℂ) ∂μ := by
  refine weighted_products μ s M X F hm hx hf hX hF ?_ w hw hv
  exact fun i h => tested_of_condExp (hm i h) (hi i h) (hx.mono fun _ hy => hy i h) (hc i h)

end SarnakK.ExteriorProducts
