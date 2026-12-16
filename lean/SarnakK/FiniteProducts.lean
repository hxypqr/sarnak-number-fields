module

public import SarnakK.FieldExterior

/-!
# Conditional mixed moments on the common exterior

For a finite set of distinct field shifts, delete those shifts and
any further finite set of field sites. The conditional product formula
holds for this common exterior, even for an odd number of factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter Topology ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

variable {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

theorem prediction_bounds (μ : Measure Y) [IsFiniteMeasure μ] (s : Finset K) :
    ∀ᵐ x ∂μ, ∀ i ∈ s, |prediction μ i x| ≤ 1 := by
  have hb : ∀ᵐ x ∂μ, ∀ i : ↥s, |prediction μ i.val x| ≤ 1 :=
    ae_all_iff.mpr fun i => prediction_bound μ _
  exact hb.mono fun x hx i hi => hx ⟨i,hi⟩

/-- Each one-site exterior must see the test, up to a null set. -/
theorem FieldExterior.test_products (h : FieldExterior μ)
    (s : Finset K) (w : Y → ℂ) (hw : Integrable w μ)
    (hv : ∀ i ∈ s, AEStronglyMeasurable[omitting (timedBase K) timedSign i] w μ) :
    (∫ x, w x * ∏ i ∈ s, (timedSign i x : ℂ) ∂μ) =
      ∫ x, w x * ∏ i ∈ s, (prediction μ i x : ℂ) ∂μ := by
  refine ExteriorProducts.conditional_products μ s
    (fun i => omitting (timedBase K) timedSign i)
    (fun i => timedSign i) (fun i => prediction μ i)
    (fun i _ => omitting_le (timedBase_le K) timedSign_measurable _)
    (Eventually.of_forall fun x i _ => abs_readSign_le i x.2)
    (prediction_bounds μ s) ?_ ?_ (fun i _ => timedSign_integrable μ _)
    (fun _ _ => EventuallyEq.rfl) w hw hv
  · intro i _ j _ hji
    exact (other_measurable (B := timedBase K) (U := timedSign) hji).stronglyMeasurable.aestronglyMeasurable
  · intro i _ j _
    exact (h {i} j).mono (finiteExterior_site (Finset.mem_singleton_self i))

theorem FieldExterior.setIntegral_products (h : FieldExterior μ)
    (s : Finset K) (A : Set Y) (hA' : MeasurableSet A)
    (hv : ∀ i ∈ s, AEStronglyMeasurable[omitting (timedBase K) timedSign i]
      (A.indicator (fun _ => (1 : ℂ))) μ) :
    (∫ x in A, ∏ i ∈ s, prediction μ i x ∂μ) =
      ∫ x in A, ∏ i ∈ s, timedSign i x ∂μ := by
  let w := A.indicator (fun _ => (1 : ℂ))
  have hw : Integrable w μ := (integrable_const _).indicator hA'
  have he := h.test_products s w hw hv
  have aux (f : Y → ℂ) : (∫ x, w x * f x ∂μ) = ∫ x in A, f x ∂μ := by
    rw [← integral_indicator hA']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [w,hx]
  rw [aux,aux] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [Complex.ofReal_prod]
  exact he.symm

theorem sign_prod_integrable_of_bound (s : Finset K) (F : K → Y → ℝ)
    (hm : ∀ i, Measurable (F i)) (hb : ∀ᵐ x ∂μ, ∀ i ∈ s, |F i x| ≤ 1) :
    Integrable (fun x => ∏ i ∈ s, F i x) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (Finset.measurable_prod (f := F) s (fun i _ => hm i)).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i hi => by rw [Real.norm_eq_abs]; exact hx i hi)

omit [IsFiniteMeasure μ] in
theorem FieldExterior.prod_outside (h : FieldExterior μ) (s : Finset K) (E : Finset K) :
    AEStronglyMeasurable[finiteExterior E] (fun x => ∏ i ∈ s, prediction μ i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact aestronglyMeasurable_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h E i).mul ih

set_option maxHeartbeats 1200000 in
/-- The product of the original one-site predictors is a version of the
conditional mean of the whole word given all observations outside E. -/
theorem FieldExterior.product_delete (h : FieldExterior μ)
    (s : Finset K) (E : Finset K) (hs : ∀ i ∈ s, i ∈ E) :
    (fun x => ∏ i ∈ s, prediction μ i x) =ᵐ[μ]
      μ[(fun x => ∏ i ∈ s, timedSign i x) | finiteExterior E] := by
  have hi := sign_prod_integrable_of_bound (μ := μ) s (fun i => timedSign i)
    (fun i => timedSign_measurable _) (Eventually.of_forall fun x i _ =>
      abs_readSign_le i x.2)
  have hf := sign_prod_integrable_of_bound s (fun i => prediction μ i)
    (fun i => prediction_measurable μ _) (prediction_bounds μ s)
  refine ae_eq_condExp_of_forall_setIntegral_eq (finiteExterior_le E) hi
    (fun _ _ _ => hf.integrableOn) ?_ (h.prod_outside s E)
  intro A hA _
  have hA' := finiteExterior_le E A hA
  apply h.setIntegral_products s A hA'
  intro i hi
  have hm : MeasurableSet[omitting (timedBase K) timedSign i] A :=
    finiteExterior_site (hs i hi) A hA
  exact (measurable_const.indicator hm).stronglyMeasurable.aestronglyMeasurable

end SarnakK.OrdinaryLaw
