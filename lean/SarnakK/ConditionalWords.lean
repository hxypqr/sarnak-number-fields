module

public import SarnakK.PredictionField
public import SarnakK.LimitSigns

/-!
# The conditional law of a finite sign word

Expand the product of affine functions into squarefree monomials.
This converts the conditional moment formula to an exact probability
for every binary cylinder, including the empty word. No countable
intersection over all real-valued coefficient functions is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

private def wordCoeff (s : Finset K) (a b : K → ℝ) (t : Finset K) : ℝ :=
  (∏ i ∈ t, b i) * ∏ i ∈ s \ t, a i

private theorem affine_expand (s : Finset K) (a b : K → ℝ) (X : K → Y → ℝ) :
    (fun x => ∏ i ∈ s, (b i * X i x + a i)) =
      ∑ t ∈ s.powerset, wordCoeff s a b t • (fun x => ∏ i ∈ t, X i x) := by
  funext x
  rw [Finset.sum_apply,Finset.prod_add (fun i => b i * X i x) a s]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib,Pi.smul_apply,smul_eq_mul,wordCoeff]
  ring

variable {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

set_option maxHeartbeats 1200000 in
theorem FieldExterior.conditional_affine (h : FieldExterior μ) (s : Finset K) (a b : K → ℝ) :
    (fun x => ∏ i ∈ s, (b i * prediction μ i x + a i)) =ᵐ[μ]
      μ[(fun x => ∏ i ∈ s, (b i * timedSign i x + a i)) | predictionField μ] := by
  rw [affine_expand s a b (prediction μ),affine_expand s a b timedSign]
  let F (t : Finset K) := wordCoeff s a b t • (fun x : Y => ∏ i ∈ t, timedSign i x)
  have hi (t : Finset K) (_ : t ∈ s.powerset) : Integrable (F t) μ :=
    Integrable.smul (wordCoeff s a b t) (sign_product_integrable μ t)
  refine EventuallyEq.trans ?_ (condExp_finsetSum hi (predictionField μ)).symm
  have he (t : Finset K) : wordCoeff s a b t • (fun x => ∏ i ∈ t, prediction μ i x) =ᵐ[μ]
      μ[F t | predictionField μ] := by
    refine EventuallyEq.trans ?_ (condExp_smul (μ := μ) (wordCoeff s a b t)
      (fun x => ∏ i ∈ t, timedSign i x) (predictionField μ)).symm
    filter_upwards [h.conditional_moments t] with x hx
    exact congrArg (fun z : ℝ => wordCoeff s a b t * z) hx
  have hall := ae_all_iff.mpr (fun t : ↥s.powerset => he t.val)
  filter_upwards [hall] with x hx
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun t ht => hx ⟨t,ht⟩)

def signCylinder (s : Finset K) (σ : K → ℝ) : Set Y :=
  {x | ∀ i ∈ s, timedSign i x = σ i}

theorem signCylinder_measurable (s : Finset K) (σ : K → ℝ) :
    MeasurableSet (signCylinder s σ) := by
  have he : signCylinder s σ = ⋂ i : ↥s, {x : Y | timedSign i.val x = σ i.val} := by
    ext x
    simp only [signCylinder,Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h i => h i.val i.property,fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (timedSign_measurable i.val) measurable_const

private theorem binary_factor {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
    y / 2 * x + 1 / 2 = if x = y then 1 else 0 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hy with rfl | rfl <;> norm_num

theorem FieldExterior.conditional_word (h : FieldExterior μ)
    (hx : ∀ᵐ x ∂μ, ∀ i : K, |timedSign i x| = 1)
    (s : Finset K) (σ : K → ℝ) (hσ : ∀ i ∈ s, |σ i| = 1) :
    (fun x => ∏ i ∈ s, ((1 + σ i * prediction μ i x) / 2)) =ᵐ[μ]
      μ[(signCylinder s σ).indicator (fun _ => (1 : ℝ)) | predictionField μ] := by
  have hp := h.conditional_affine s (fun _ => 1/2) (fun i => σ i / 2)
  refine EventuallyEq.trans (Eventually.of_forall fun x => ?_)
    (hp.trans (condExp_congr_ae ?_))
  · exact Finset.prod_congr rfl fun i _ => by ring
  filter_upwards [hx] with x hxx
  by_cases hm : x ∈ signCylinder s σ
  · rw [Set.indicator_of_mem hm]
    refine Finset.prod_eq_one fun i hi => ?_
    rw [binary_factor (hxx i) (hσ i hi),ite_eq_left (hm i hi)]
  · rw [Set.indicator_of_notMem hm]
    change ¬ ∀ i ∈ s, timedSign i x = σ i at hm
    push Not at hm
    obtain ⟨i,hi,hne⟩ := hm
    exact Finset.prod_eq_zero hi ((binary_factor (hxx i) (hσ i hi)).trans (ite_eq_right hne))

set_option maxHeartbeats 1200000 in
/-- The two conclusions of the exterior lemma on a bounded Jordan window.
The second conclusion is conditional independence in finite-cylinder form. -/
theorem TimedSamples.exterior_law {e : Coordinates K}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    (h : TimedSamples e Ω R (U : Filter ℕ) μ) (hΩ : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (hR : Tendsto R atTop atTop)
    (hu : (U : Filter ℕ) ≤ atTop) (hp : Hecke.PrimeWindows K) :
    FieldExterior μ ∧ ∀ (s : Finset K) (σ : K → ℝ), (∀ i ∈ s, |σ i| = 1) →
      (fun x => ∏ i ∈ s, ((1 + σ i * prediction μ i x) / 2)) =ᵐ[μ]
        μ[(signCylinder s σ).indicator (fun _ => (1 : ℝ)) | predictionField μ] := by
  have hf := h.field_exterior hΩ hbd hR hu hp
  have hs := ae_all_abs_readSign_eq_one e Ω (μ.map Prod.snd) R (hR.mono_left hu) h.forget
  exact ⟨hf, hf.conditional_word (ae_of_ae_map (μ := μ) measurable_snd.aemeasurable hs)⟩

end SarnakK.OrdinaryLaw
