module

public import SarnakK.PrefixBridgeAverage
public import SarnakK.TraceDilation

/-!
# Removing a finite family of prefixes on the source window

A prefix choice includes its probability in the weight. A single
observation is used for every top prime. The contribution of the
normalization is estimated just once under the source law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

structure PrefixBundle (e : Coordinates K) (ι : Type) where
  d : ι → 𝓞 K
  ne : ∀ i, d i ≠ 0
  w : ι → TimedOrbit K → ℝ
  wmeas : ∀ i, Measurable (w i)
  nonneg : ∀ i y, 0 ≤ w i y
  cap : ι → ℝ
  bounded : ∀ i y, w i y ≤ cap i
  C : ι → TimedOrbit K → ℝ
  meas : ∀ i, Measurable (C i)
  unit : ∀ i y, |C i y| ≤ 1

variable {e : Coordinates K} {ι : Type} (D : PrefixBundle e ι)

def PrefixBundle.word (i : ι) (y : Y) : ℝ :=
  -weight .liouville (D.d i) * D.C i (timedDilate e (D.d i) y)

theorem PrefixBundle.word_measurable (i : ι) : Measurable (D.word i) := by
  let _ := timed_borel K
  exact measurable_const.mul ((D.meas i).comp (continuous_timedDilate e _).measurable)

theorem PrefixBundle.word_bound (i : ι) (y : Y) : |D.word i y| ≤ 1 := by
  rw [word,abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) (D.unit i _)).trans (abs_weight_le_one _ _)

variable [Fintype ι]

def PrefixBundle.observe (y : Y) : ℝ :=
  prefixAverage (fun i => D.w i y) (fun i => D.word i y)

theorem PrefixBundle.observe_measurable : Measurable D.observe := by
  unfold observe prefixAverage
  exact (Finset.measurable_sum _ (fun i _ => (D.wmeas i).mul (D.word_measurable i))).div
    (measurable_const.max (Finset.measurable_sum _ (fun i _ => D.wmeas i)))

theorem PrefixBundle.observe_bound (y : Y) : |D.observe y| ≤ 1 :=
  prefixAverage_bound (fun i => D.nonneg i y) (fun i => D.word_bound i y)

def PrefixBundle.defect (y : Y) : ℝ := ((∑ i, D.w i y) - 1)^2

theorem PrefixBundle.defect_integrable (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable D.defect μ := by
  have hm : Measurable D.defect :=
    ((Finset.measurable_sum _ (fun i _ => D.wmeas i)).sub measurable_const).pow_const 2
  refine (integrable_const (μ := μ) (((∑ i, D.cap i) + 1)^2)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with y
  rw [defect,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_of_nonneg (Finset.sum_nonneg (fun i _ => D.nonneg i y))]
  exact add_le_add (Finset.sum_le_sum (fun i _ => D.bounded i y)) le_rfl

variable (μ : Measure (TimedOrbit K)) [IsFiniteMeasure μ] (p : 𝓞 K)

def PrefixBundle.error (i : ι) (y : Y) : ℝ :=
  D.w i y * (D.word i (timedDilate e p y) - prediction μ 0 y)^2

omit [Fintype ι] in
theorem PrefixBundle.error_integrable (i : ι) : Integrable (D.error μ p i) μ := by
  let _ := timed_borel K
  have hm : Measurable (D.error μ p i) := (D.wmeas i).mul
    ((((D.word_measurable i).comp (continuous_timedDilate e p).measurable).sub
      (prediction_measurable μ 0)).pow_const 2)
  refine (integrable_const (μ := μ) (D.cap i * (2:ℝ)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [prediction_bound μ 0] with y hy
  rw [error,Real.norm_of_nonneg (mul_nonneg (D.nonneg i y) (sq_nonneg _))]
  refine mul_le_mul (D.bounded i y) ?_ (sq_nonneg _) ((D.nonneg i y).trans (D.bounded i y))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (by linarith only [hy,D.word_bound i (timedDilate e p y)])) 2

def PrefixBundle.cost : ℝ := ∑ i, ∫ y, D.error μ p i y ∂μ

theorem PrefixBundle.source_le (hw : ∀ᵐ y ∂μ, ∀ i, D.w i (timedDilate e p y) = D.w i y) :
    sourceSquare e p μ D.observe ≤ 2 * (D.cost μ p + ∫ y, D.defect y ∂μ) := by
  have hi := D.error_integrable μ p
  have hs := integrable_finsetSum Finset.univ (f := D.error μ p) (fun i _ => hi i)
  unfold sourceSquare cost
  rw [← integral_finsetSum _ (f := D.error μ p) (fun i _ => hi i),
    ← integral_add hs (D.defect_integrable μ),← integral_const_mul]
  have hm := (hs.add (D.defect_integrable μ)).const_mul (2:ℝ)
  refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hm ?_
  filter_upwards [hw,prediction_bound μ 0] with y hy hb
  change (D.observe (timedDilate e p y) - prediction μ 0 y)^2 ≤
    2 * ((∑ i, D.error μ p i y) + D.defect y)
  unfold observe
  simp only [hy]
  exact prefixAverage_sq (fun i => D.nonneg i y) _ hb

end SarnakK.OrdinaryLaw
