module

public import SarnakK.LawEntropySite
public import SarnakK.LawEntropyReindex
public import SarnakK.PrefixBridgeReplacement

/-!
# Transport of one row to the common preceding window

First change variables separately at each site. Extend the inverse
window to the preceding window, using restriction of the exterior
predictions. Then count the current sites over each earlier index.
The only geometric input left in the inequality is a ratio of the
window masses, the block sizes and the row norm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {T P : Ideal (𝓞 K)} {a : 𝓞 K}
    {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ρ : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]

def siteSquare (e : Coordinates K) (μ : Measure Y) (hT : T ≠ ⊥)
    (W : (𝓞 K ⧸ T) → ℝ) (i : 𝓞 K) (g : Y → ℝ) (y : Y) : ℝ :=
  W (readIdeal e T hT y.2 + Ideal.Quotient.mk T i) * (prediction μ (i : K) y - g y)^2

theorem siteSquare_integrable [Fintype (𝓞 K ⧸ T)] (e : Coordinates K) (μ : Measure Y)
    [IsFiniteMeasure μ] (hT : T ≠ ⊥) (W : (𝓞 K ⧸ T) → ℝ) (i : 𝓞 K)
    (g : Y → ℝ) (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    Integrable (siteSquare e μ hT W i g) μ := by
  refine prefix_residue_integrable e hT (fun r => W (r + Ideal.Quotient.mk T i))
    (E := fun y => (prediction μ (i : K) y - g y)^2) ?_
  refine Integrable.of_bound (((prediction_measurable μ _).sub hg).pow_const 2).aestronglyMeasurable
    4 ?_
  filter_upwards [prediction_bound μ (i : K)] with y hy
  have ht : |prediction μ (i : K) y - g y| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hy,hb y])
  rw [Real.norm_eq_abs,abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by norm_num)

theorem TimedSamples.siteSquare_mono [Fintype (𝓞 K ⧸ T)]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΨ : Bornology.IsBounded Ψ) (hs : Ω ⊆ Ψ) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ)
    (hT : T ≠ ⊥) (W : (𝓞 K ⧸ T) → ℝ) (hw : ∀ r, 0 ≤ W r)
    (i : 𝓞 K) (g : Y → ℝ) (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1) :
    (∫ y, siteSquare e μ hT W i g y ∂μ) ≤ ∫ y, siteSquare e ρ hT W i g y ∂ρ := by
  have hle : μ ≤ ρ := by
    rw [← h.restrict hΨ hs hb hR hρ]
    exact Measure.restrict_le_self
  refine le_trans ?_ (integral_mono_measure hle
    (Eventually.of_forall fun _ => mul_nonneg (hw _) (sq_nonneg _))
    (siteSquare_integrable e ρ hT W i g hg hG))
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [h.predict_restrict hΨ hs hb hR hρ (i : K)] with y hy
  simp only [siteSquare,hy]

variable {v : V → 𝓞 K} {u : J → 𝓞 K}

def coverWord (e : Coordinates K) (C : RowCover P a v u) (g : Y → J → ℝ)
    (y : Y) (x : V) : ℝ :=
  weight .liouville a * g (messageState e C.nonzero C.ne C.rep y) (C.index x)

def markedWeight (hTP : T ≤ P) (W : (𝓞 K ⧸ T) → ℝ) (r : 𝓞 K ⧸ T) : ℝ :=
  (if Ideal.Quotient.factor hTP r = 0 then (Ideal.absNorm P : ℝ) else 0) * W r

theorem coverWord_integrable [Fintype (𝓞 K ⧸ T)] [Fintype (𝓞 K ⧸ P)]
    (e : Coordinates K) (μ : Measure Y) [IsFiniteMeasure μ]
    (C : RowCover P a v u) (hT : T ≠ ⊥) (hTP : T ≤ P)
    (W : (𝓞 K ⧸ T) → ℝ) (g : Y → J → ℝ) (hg : Measurable g)
    (hb : ∀ y i, |g y i| ≤ 1) (x : V) :
    Integrable (siteSquare e μ hT (markedWeight hTP W) (v x)
      (fun y => coverWord e C g y x)) μ := by
  refine siteSquare_integrable e μ hT _ _ _ ?_ ?_
  · exact measurable_const.mul (((measurable_pi_apply (C.index x)).comp hg).comp
      (measurable_messageState e C.nonzero C.ne C.rep))
  intro y
  rw [coverWord,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one .liouville _)).trans (hb _ _)

variable [Fintype V] [Fintype J] [Nonempty J] [Fintype (𝓞 K ⧸ T)] [Fintype (𝓞 K ⧸ P)]

set_option maxHeartbeats 1800000 in
theorem TimedSamples.transport_row (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hρ : TimedSamples e Ψ R (U : Filter ℕ) ρ) (hΨ : Bornology.IsBounded Ψ)
    (hs : (timeMul e a) ⁻¹' Ω ⊆ Ψ) (C : RowCover P a v u) (hv : Function.Injective v)
    (hT : T ≠ ⊥) (hTP : T ≤ P)
    (W : (𝓞 K ⧸ T) → ℝ) (hw : ∀ r, 0 ≤ W r)
    (hu : ∀ r, W (Ideal.Quotient.mk T a * r) = W r)
    (g : Y → J → ℝ) (hg : Measurable g) (hG : ∀ y i, |g y i| ≤ 1)
    {η : ℝ} (hsize : (μ.real Set.univ)⁻¹ *
      ((Ideal.absNorm P : ℝ)^2 * Fintype.card J / Fintype.card V) ≤ η * (ρ.real Set.univ)⁻¹) :
    (∫ y, 𝔼 x, siteSquare e μ hT (markedWeight hTP W) (v x)
      (fun z => coverWord e C g z x) y ∂unitMass μ) ≤ η * wordError e ρ T hT W u g := by
  let F x := siteSquare e μ hT (markedWeight hTP W) (v x) (fun y => coverWord e C g y x)
  let G i := siteSquare e ρ hT W (u i) (fun y => g y i)
  have hi (x) : Integrable (F x) μ := coverWord_integrable e μ C hT hTP W g hg hG x
  have hj (i) : Integrable (G i) ρ := siteSquare_integrable e ρ hT W (u i) _
    ((measurable_pi_apply i).comp hg) (fun y => hG y i)
  have hpos (i) : 0 ≤ ∫ z, G i z ∂ρ :=
    integral_nonneg fun _ => mul_nonneg (hw _) (sq_nonneg _)
  obtain ⟨ν,hν,_⟩ := timed_limit e _ (timeMul_preimage_bounded e C.nonzero hΩ) R U hR
  have he (x) : (∫ y, F x y ∂μ) ≤ (Ideal.absNorm P : ℝ) * ∫ z, G (C.index x) z ∂ρ := by
    have hme := (measurable_pi_apply (C.index x)).comp hg
    refine le_trans (le_of_eq (h.single_row_error hΩ hb hR C.nonzero hν C.ne C.generated
      C.rep C.residue hT hTP W hu (v x) (u (C.index x)) (C.cover x)
      (fun y => g y (C.index x)) hme)) ?_
    exact mul_le_mul_of_nonneg_left (hν.siteSquare_mono hΨ hs
      (timeMul_preimage_null e C.nonzero hb) hR hρ hT W hw _ _ hme (fun y => hG y _))
      (Nat.cast_nonneg _)
  have he' := C.mean_bound hv (fun x => ∫ y, F x y ∂μ) (fun i => ∫ z, G i z ∂ρ) hpos he
  change (∫ y, 𝔼 x, F x y ∂unitMass μ) ≤ η * ∫ z, 𝔼 i, G i z ∂unitMass ρ
  rw [unitMass_integral,unitMass_integral,integral_rows F hi,integral_rows G hj]
  refine (mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsize (Finset.expect_nonneg fun i _ => hpos i)

end SarnakK.OrdinaryLaw
