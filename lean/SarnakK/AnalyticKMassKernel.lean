module

public import SarnakK.AnalyticKMassPolar

/-!
# Integration of the periodized radial profile

Joint measurability follows from angular continuity and radial
measurability. The cone identity applied to the norm of the original
weight justifies Fubini for the periodization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped Classical ENNReal NNReal Pointwise

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem radialProfile_one_apply (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (u : ↥(normOne K)) {r : ℝ} (hr : 0 < r) :
    radialProfile 1 W hW r (QuotientGroup.mk' (normUnits K).range u) =
      ∑' e : (𝓞 K)ˣ, W (r ^ (Module.finrank ℚ K : ℝ)⁻¹ • (u * normUnits K e).val.val) := by
  rw [radialProfile,dite_eq_left hr,twistedPeriod]
  change periodize _ _ (QuotientGroup.mk u) = _
  rw [periodize_apply]
  apply tsum_congr
  intro e
  simp [CompactFourier.wave,radialSlice_apply]

theorem radialProfile_one_angle (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (x : V) (hx : mixedEmbedding.norm x ≠ 0) :
    radialProfile 1 W hW (mixedEmbedding.norm x) (massAngle x) =
      ∑' e : (𝓞 K)ˣ, W (e • x) := by
  have hp : 0 < mixedEmbedding.norm x := (mixedEmbedding.norm_nonneg _).lt_of_ne hx.symm
  rw [massAngle,radialProfile_one_apply W hW _ hp]
  apply tsum_congr
  intro e
  change W (radius x • ((direction x).val.val * (normUnits K e).val.val)) = _
  rw [direction_val hx,← smul_mul_assoc,smul_inv_smul₀ (radius_pos hx).ne',mul_comm]
  rfl

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]

theorem measurable_radialProfile_one (W : C(V, ℂ)) (hW : HasCompactSupport W) :
    Measurable (fun p : ℝ × AngQuot K => radialProfile 1 W hW p.1 p.2) := by
  let : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let : Countable (𝓞 K)ˣ := _root_.Units.val_injective.countable
  let := massAngle_secondCountable K
  let f (z : AngQuot K) (r : ℝ) := radialProfile 1 W hW r z
  have hf (z) : Measurable (f z) := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
    let g (r : ℝ) := ∑' e : (𝓞 K)ˣ, W (r ^ (Module.finrank ℚ K : ℝ)⁻¹ • (u * normUnits K e).val.val)
    have hg : Measurable g := by
      unfold g
      apply Measurable.tsum
      intro e
      have hc : Continuous (fun r : ℝ => r ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
        continuous_id.rpow_const (fun _ => Or.inr (by positivity))
      exact (W.continuous.comp (hc.smul (continuous_const
        (y := (u * normUnits K e).val.val)))).measurable
    have he : f (QuotientGroup.mk' (normUnits K).range u) = (Ioi 0).indicator g := by
      funext r
      by_cases hr : 0 < r
      · exact (radialProfile_one_apply W hW u hr).trans (indicator_of_mem hr g).symm
      · simp [f,radialProfile,hr]
    rw [he]
    exact hg.indicator measurableSet_Ioi
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := f) (fun r => (radialProfile 1 W hW r).continuous) hf
  exact h.comp measurable_swap

theorem mass_normLeOne_real (K : Type) [Field K] [NumberField K] :
    volume.real (normLeOne K) =
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K * regulator K := by
  rw [Measure.real,volume_normLeOne,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.coe_toReal,NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (regulator_pos K).le]

theorem mass_normLeOne_pos (K : Type) [Field K] [NumberField K] :
    0 < volume.real (normLeOne K) := by
  rw [mass_normLeOne_real]
  exact mul_pos (by positivity) (regulator_pos K)

variable (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem integrable_radialProfile_one (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → W x = 0) :
    Integrable (fun p : ℝ × AngQuot K => radialProfile 1 W hW p.1 p.2)
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hpos : volume (normLeOne K) ≠ 0 := (ENNReal.toReal_pos_iff.mp (mass_normLeOne_pos K)).1.ne'
  have hW' := W.continuous.integrable_of_hasCompactSupport hW (μ := volume)
  have hp := massPolar_preserving μ
  rw [← integrable_smul_measure hpos (volume_normLeOne_ne_top K),
    ← hp.integrable_comp (measurable_radialProfile_one W hW).aestronglyMeasurable]
  refine ⟨((measurable_radialProfile_one W hW).comp hp.measurable).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  have hi : (∫⁻ x in fundamentalCone K, ∑' e : (𝓞 K)ˣ, ‖W (e • x)‖ₑ) < ∞ := by
    rw [mass_lintegral_unfold (fun x => ‖W x‖ₑ) W.continuous.measurable.enorm
      (fun x hx => by simp [hz x hx])]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hW'.2.ne)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hi
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalCone K)] with x hx
  change ‖radialProfile 1 W hW (mixedEmbedding.norm x) (massAngle x)‖ₑ ≤ _
  rw [radialProfile_one_angle W hW x (norm_pos_of_mem hx).ne']
  exact enorm_tsum_le_tsum_enorm

theorem mass_mellin_cone (W : C(V, ℂ)) (hW : HasCompactSupport W)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → W x = 0) :
    (volume.real (normLeOne K) : ℂ) * mellin (radialCoeff μ 1 W hW 1) 1 =
      (torsionOrder K : ℂ) * ∫ x, W x := by
  let F (p : ℝ × AngQuot K) := radialProfile 1 W hW p.1 p.2
  have hf : Measurable F := measurable_radialProfile_one W hW
  have hi := integrable_radialProfile_one μ W hW hz
  have hp := massPolar_preserving μ
  have hh := integral_map (μ := volume.restrict (fundamentalCone K))
    hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq,integral_smul_measure,integral_prod F hi,Complex.real_smul] at hh
  have hc : mellin (radialCoeff μ 1 W hW 1) 1 =
      ∫ r : ℝ in Ioi 0, ∫ z, F (r,z) ∂μ := by
    rw [radialCoeff_eq]
    simp [mellin,CompactFourier.coeff,F]
  rw [hc,Measure.real,hh,
    ← mass_integral_unfold W W.continuous.measurable (W.continuous.integrable_of_hasCompactSupport hW) hz]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalCone K)] with x hx
  exact radialProfile_one_angle W hW x (norm_pos_of_mem hx).ne'

end SarnakK.Hecke

