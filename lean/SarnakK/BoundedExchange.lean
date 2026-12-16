module

public import SarnakK.ExteriorSwap
public import SarnakK.ExteriorLimit

/-!
# A bounded exchange gives an exterior approximation

On finite windows the bounds for the individual marks and words supply
all integrability assumptions in the exchange inequality. The clipped
predictor is measurable in the smaller sigma algebra. The common error
on the second window is allowed to have either sign.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ExteriorSwap
open MeasureTheory Filter
open scoped MeasureTheory BigOperators

private theorem integrable_bounded_real {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    [IsFiniteMeasure ν] {f : Z → ℝ} {B : ℝ} (hf : Measurable f)
    (h : ∀ᵐ y ∂ν, |f y| ≤ B) : Integrable f ν := by
  refine (integrable_const (μ := ν) B).mono' hf.aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using h

private theorem integrable_bounded_square {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    [IsFiniteMeasure ν] {f : Z → ℝ} {B : ℝ} (hf : Measurable f)
    (h : ∀ᵐ y ∂ν, |f y| ≤ B) : Integrable (fun y => f y ^ 2) ν := by
  refine integrable_bounded_real (B := B ^ 2) ?_ ?_
  · simp only [sq]
    exact hf.mul hf
  · filter_upwards [h] with y hy
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2

private theorem abs_sum_unit {I Z : Type} [Fintype I] (u : I → Z → ℝ)
    (hu : ∀ i z, 0 ≤ u i z ∧ u i z ≤ 1) (z : Z) :
    |∑ i, u i z| ≤ (Fintype.card I : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_of_nonneg (hu i z).1]
      exact (hu i z).2
    _ = _ := by simp

variable {I X Y : Type} [Fintype I] {m : MeasurableSpace X}
    [mX : MeasurableSpace X] [MeasurableSpace Y]

/-- One exchange at precision δ, with no extra cost in the change of
variables. The conclusion includes integrability of the squared error
for use in `ExteriorProducts.Approx`. -/
theorem approx_of_bounded_exchange {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} [IsFiniteMeasure ν] (hm : m ≤ mX)
    (F : X → ℝ) (p b : I → X → ℝ) (q : I → Y → ℝ) (e : Y → ℝ)
    {δ V L : ℝ} (hδ : 0 < δ) (hV : 0 < V) (hL : 0 < L)
    (mF : Measurable F) (mp : ∀ i, Measurable[m] (p i)) (mb : ∀ i, Measurable[m] (b i))
    (mq : ∀ i, Measurable (q i)) (me : Measurable e)
    (hF : ∀ᵐ x ∂μ, |F x| ≤ 1) (hp : ∀ i x, 0 ≤ p i x ∧ p i x ≤ 1)
    (hb : ∀ i x, |b i x| ≤ 1) (hq : ∀ i y, 0 ≤ q i y ∧ q i y ≤ 1)
    (he : ∀ᵐ y ∂ν, |e y| ≤ 2)
    (hmass : μ.real Set.univ ≤ V ^ 2)
    (hvar : (∫ x, ((∑ i, p i x) - 1) ^ 2 ∂μ) ≤ δ ^ 2)
    (hsecond : (∫ y, (∑ i, q i y) ^ 2 ∂ν) ≤ L ^ 2)
    (hfit : (∫ y, e y ^ 2 ∂ν) ≤ δ ^ 2)
    (hswap : ∀ i, (∫ x, p i x * |F x - b i x| ∂μ) ≤ ∫ y, q i y * e y ∂ν) :
    ∃ g : X → ℝ, AEStronglyMeasurable[m] g μ ∧
      Integrable (fun y => (F y - g y) ^ 2) μ ∧
      (∫ y, (F y - g y) ^ 2 ∂μ) ≤ 2 * (δ * V + L * δ) := by
  let _ : MeasurableSpace X := mX
  have mpg (i : I) : Measurable (p i) := (mp i).mono hm le_rfl
  have mbg (i : I) : Measurable (b i) := (mb i).mono hm le_rfl
  have mg : Measurable[m] (predictor p b) := by
    have hc : Continuous clip := by unfold clip; fun_prop
    have hsum : Measurable[m] (fun x => ∑ i, p i x * b i x) := by
      apply Finset.measurable_sum
      exact fun i _ => (mp i).mul (mb i)
    exact hc.measurable.comp hsum
  have mg' : Measurable (predictor p b) := mg.mono hm le_rfl
  have ig : Integrable (fun x => (F x - predictor p b x) ^ 2) μ := by
    refine integrable_bounded_square (B := 2) (mF.sub mg') ?_
    filter_upwards [hF] with x hx
    exact (abs_sub _ _).trans ((add_le_add hx (predictor_bound p b x)).trans (by norm_num))
  have mleft : Measurable (fun x => (∑ i, p i x) - 1) := by
    have ms : Measurable (fun x => ∑ i, p i x) := by
      apply Finset.measurable_sum
      exact fun i _ => mpg i
    exact ms.sub measurable_const
  have bleft : ∀ᵐ x ∂μ, |(∑ i, p i x) - 1| ≤ (Fintype.card I : ℝ) + 1 := by
    refine Eventually.of_forall fun x => ?_
    exact (abs_sub _ _).trans (add_le_add (abs_sum_unit p hp x) (by norm_num))
  have mright : Measurable (fun y => ∑ i, q i y) := by
    apply Finset.measurable_sum
    exact fun i _ => mq i
  have bright : ∀ᵐ y ∂ν, |∑ i, q i y| ≤ (Fintype.card I : ℝ) :=
    Eventually.of_forall (abs_sum_unit q hq)
  have ib (i : I) : Integrable (fun x => p i x * |F x - b i x|) μ := by
    have habs : Measurable (fun x => |F x - b i x|) := (mF.sub (mbg i)).abs
    refine integrable_bounded_real (B := 2) ((mpg i).mul habs) ?_
    filter_upwards [hF] with x hx
    rw [abs_mul, abs_of_nonneg (hp i x).1, abs_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hp i x).2).trans ?_
    exact (abs_sub _ _).trans ((add_le_add hx (hb i x)).trans (by norm_num))
  have iqe (i : I) : Integrable (fun y => q i y * e y) ν := by
    refine integrable_bounded_real (B := 2) ((mq i).mul me) ?_
    filter_upwards [he] with y hy
    rw [abs_mul, abs_of_nonneg (hq i y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq i y).2).trans hy
  refine ⟨predictor p b, mg.stronglyMeasurable.aestronglyMeasurable, ig, ?_⟩
  have h := predictor_error (μ := μ) (ν := ν) (A := 1) F p b q e hδ hV hL hδ zero_le_one hF
    (Eventually.of_forall fun x i => (hp i x).1) ig
    (integrable_bounded_real mleft bleft) (integrable_bounded_square mleft bleft)
    (integrable_bounded_square mright bright) (integrable_bounded_square me he)
    ib iqe hmass hvar hsecond hfit (fun i => by simpa only [one_mul] using hswap i)
  simpa only [one_mul] using h

end SarnakK.ExteriorSwap
