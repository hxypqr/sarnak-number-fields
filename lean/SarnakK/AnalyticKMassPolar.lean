module

public import SarnakK.AnalyticKMassCone

/-!
# Polar coordinates on the fundamental cone

The first coordinate is the absolute norm, not its logarithm.
The angular coordinate is the direction taken modulo integral units.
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

variable (K)

def coneCut (r : ℝ) : Set V :=
  mixedEmbedding.norm ⁻¹' Iic r ∩ fundamentalCone K

theorem measurableSet_coneCut (r : ℝ) :
    MeasurableSet (coneCut K r) :=
  (measurableSet_Iic.preimage (mixedEmbedding.continuous_norm K).measurable).inter
    (measurableSet_fundamentalCone K)

theorem volume_coneCut (r : ℝ) :
    volume (coneCut K r) = volume (normLeOne K) * ENNReal.ofReal r := by
  by_cases hr : 0 < r
  · let a := r ^ (Module.finrank ℚ K : ℝ)⁻¹
    have ha : 0 < a := Real.rpow_pos_of_pos hr _
    have he : a ^ Module.finrank ℚ K = r := Real.rpow_inv_natCast_pow hr.le Module.finrank_pos.ne'
    have hcut : coneCut K r = a • normLeOne K := by
      ext x
      constructor
      · rintro ⟨h,hx⟩
        change mixedEmbedding.norm x ≤ r at h
        refine ⟨a⁻¹ • x,mem_normLeOne.mpr ⟨smul_mem_of_mem hx (inv_ne_zero ha.ne'),?_⟩,
          smul_inv_smul₀ ha.ne' x⟩
        rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr ha),inv_pow,he,
          inv_mul_le_iff₀ hr,mul_one]
        exact h
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨hy,hn⟩ := mem_normLeOne.mp hy
        refine ⟨?_,smul_mem_of_mem hy ha.ne'⟩
        change mixedEmbedding.norm (a • y) ≤ r
        rw [mixedEmbedding.norm_smul,abs_of_pos ha,he]
        exact mul_le_of_le_one_right hr.le hn
    rw [hcut,Measure.addHaar_smul_of_nonneg volume ha.le,mixedEmbedding.finrank,he,mul_comm]
  · have hcut : coneCut K r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨h,hx⟩
      exact hr ((norm_pos_of_mem hx).trans_le h)
    rw [hcut,measure_empty,ENNReal.ofReal_of_nonpos (le_of_not_gt hr),mul_zero]

theorem volume_normLeOne_ne_top :
    volume (normLeOne K) ≠ ∞ := (isBounded_normLeOne (K := K)).measure_lt_top.ne

theorem volume_coneCut_ne_top (r : ℝ) :
    volume (coneCut K r) ≠ ∞ := by
  rw [volume_coneCut]
  exact ENNReal.mul_ne_top (volume_normLeOne_ne_top K) ENNReal.ofReal_ne_top

variable {K}

def massAngle (x : V) : AngQuot K := QuotientGroup.mk' (normUnits K).range (direction x)

theorem massAngle_mul (a : ↥(normOne K)) {x : V} (hx : mixedEmbedding.norm x ≠ 0) :
    massAngle (a.val.val * x) = QuotientGroup.mk' (normUnits K).range a * massAngle x := by
  have ha : mixedEmbedding.norm a.val.val = 1 := a.prop
  rw [massAngle,direction_mul (ne_of_eq_of_ne ha one_ne_zero) hx,direction_normOne,map_mul]
  rfl

theorem massAngle_unit (e : (𝓞 K)ˣ) {x : V} (hx : mixedEmbedding.norm x ≠ 0) :
    massAngle (e • x) = massAngle x := by
  have h : QuotientGroup.mk' (normUnits K).range (normUnits K e) = 1 :=
    (QuotientGroup.eq_one_iff (N := (normUnits K).range) _).mpr ⟨e,rfl⟩
  exact (massAngle_mul (normUnits K e) hx).trans (by rw [h]; exact one_mul (massAngle x))

theorem massAngle_secondCountable (K : Type) [Field K] [NumberField K] :
    SecondCountableTopology (AngQuot K) := by
  let : SecondCountableTopology ↥(normOne K) :=
    (normOne_closedEmbedding K).isEmbedding.secondCountableTopology
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (QuotientGroup.isOpenQuotientMap_mk (N := (normUnits K).range))

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]

theorem measurable_massAngle : Measurable (massAngle : V → AngQuot K) := by
  let S := {x : V | mixedEmbedding.norm x ≠ 0}
  have hm : MeasurableSet S :=
    (measurableSet_eq_fun (mixedEmbedding.continuous_norm K).measurable measurable_const).compl
  have hc : ContinuousOn massAngle S := by
    intro x hx
    exact (QuotientGroup.continuous_mk.continuousAt.comp
      (direction_continuousAt hx)).continuousWithinAt
  have he : massAngle = S.piecewise massAngle (fun _ => (1 : AngQuot K)) := by
    funext x
    by_cases hx : mixedEmbedding.norm x = 0
    · simp [S,hx,massAngle,direction]
    · exact (piecewise_eq_of_mem _ _ _ hx).symm
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hm


private def angleWindow (r : ℝ) (t : Set (AngQuot K)) : Set V :=
  mixedEmbedding.norm ⁻¹' Ioc 0 r ∩ massAngle ⁻¹' t

private theorem angleWindow_measurable (r : ℝ) {t : Set (AngQuot K)}
    (ht : MeasurableSet t) : MeasurableSet (angleWindow r t) :=
  (measurableSet_Ioc.preimage (mixedEmbedding.continuous_norm K).measurable).inter
    (ht.preimage measurable_massAngle)

private theorem angleWindow_measure (r : ℝ) {t : Set (AngQuot K)} (ht : MeasurableSet t) :
    ∫⁻ x in fundamentalCone K, (angleWindow r t).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ((volume.restrict (coneCut K r)).map massAngle) t := by
  rw [lintegral_indicator (angleWindow_measurable r ht),setLIntegral_one,
    Measure.restrict_apply (angleWindow_measurable r ht),Measure.map_apply measurable_massAngle ht,
    Measure.restrict_apply (ht.preimage measurable_massAngle)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨⟨_,h⟩,htx⟩,hx⟩
    exact ⟨htx,h,hx⟩
  · rintro ⟨htx,h,hx⟩
    exact ⟨⟨⟨norm_pos_of_mem hx,h⟩,htx⟩,hx⟩

theorem massAngle_invariant (r : ℝ) :
    ((volume.restrict (coneCut K r)).map massAngle).IsMulLeftInvariant := by
  constructor
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range z
  let z := QuotientGroup.mk' (normUnits K).range a
  have hm : Measurable (fun x : AngQuot K => z * x) := ((continuous_const (y := z)).mul (continuous_id (X := AngQuot K))).measurable
  ext t ht
  let f := (angleWindow r t).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (angleWindow_measurable r ht)
  have hz (x) (hx : mixedEmbedding.norm x = 0) : f x = 0 :=
    indicator_of_notMem (fun h => h.1.1.ne' hx) _
  have hu (e : (𝓞 K)ˣ) (x) : f (e • x) = f x := by
    have hn : mixedEmbedding.norm (e • x) = mixedEmbedding.norm x := by
      rw [unitSMul_smul,map_mul,mixedEmbedding.norm_unit,one_mul]
    by_cases hx : mixedEmbedding.norm x = 0
    · rw [hz x hx,hz _ (hn.trans hx)]
    simp only [f,indicator,angleWindow,mem_inter_iff,mem_preimage,hn,massAngle_unit e hx]
  rw [Measure.map_apply hm ht,← angleWindow_measure r (ht.preimage hm),
    ← angleWindow_measure r ht]
  refine Eq.trans ?_ (mass_cone_invariant a f hf hz hu)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalCone K)] with x hx
  have hn : mixedEmbedding.norm a.val.val = 1 := a.prop
  simp only [f,indicator,angleWindow,mem_inter_iff,mem_preimage,map_mul,hn,one_mul,
    massAngle_mul a (norm_pos_of_mem hx).ne',z]

variable (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem massAngle_map (r : ℝ) :
    (volume.restrict (coneCut K r)).map massAngle = volume (coneCut K r) • μ := by
  let ν := (volume.restrict (coneCut K r)).map massAngle
  have he : ν univ = volume (coneCut K r) := by
    simp [ν,Measure.map_apply measurable_massAngle]
  let : IsFiniteMeasure ν := ⟨by rw [he]; exact lt_top_iff_ne_top.mpr (volume_coneCut_ne_top K r)⟩
  let : ν.IsMulLeftInvariant := massAngle_invariant r
  let := massAngle_secondCountable K
  have h := Measure.isMulLeftInvariant_eq_smul ν μ
  rw [ENNReal.smul_def] at h
  have hc := congrArg (fun m : Measure (AngQuot K) => m univ) h
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hc
  rw [he] at hc
  exact h.trans (by rw [← hc])

theorem massPolar_preserving :
    MeasurePreserving (fun x : V => (mixedEmbedding.norm x,massAngle x))
      (volume.restrict (fundamentalCone K))
      (volume (normLeOne K) • ((volume.restrict (Ioi (0 : ℝ))).prod μ)) := by
  have hp : Measurable (fun x : V => (mixedEmbedding.norm x,massAngle x)) :=
    (mixedEmbedding.continuous_norm K).measurable.prodMk measurable_massAngle
  let ν : Measure ℝ := volume (normLeOne K) • volume.restrict (Ioi (0 : ℝ))
  have he (r : ℝ) : ν (Iic r) = volume (coneCut K r) := by
    rw [volume_coneCut]
    simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic,
      inter_comm (Iic r),Ioi_inter_Iic,Real.volume_Ioc,sub_zero]
  let C : ν.FiniteSpanningSetsIn (range Iic) :=
    ⟨fun i => Iic i,fun i => ⟨_,rfl⟩,fun i => by
      rw [he]
      exact lt_top_iff_ne_top.mpr (volume_coneCut_ne_top K i),
      eq_univ_of_forall fun x => by
        obtain ⟨i,hi⟩ := exists_nat_ge x
        exact mem_iUnion.mpr ⟨i,hi⟩⟩
  refine ⟨hp,?_⟩
  rw [← Measure.prod_smul_left]
  symm
  refine Measure.prod_eq_generateFrom (borel_eq_generateFrom_Iic (α := ℝ)).symm
    MeasurableSpace.generateFrom_measurableSet isPiSystem_Iic
    MeasurableSpace.isPiSystem_measurableSet C μ.toFiniteSpanningSetsIn ?_
  rintro _ ⟨r,rfl⟩ t ht
  change MeasurableSet t at ht
  have h := congrArg (fun m : Measure (AngQuot K) => m t) (massAngle_map μ r)
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply measurable_massAngle ht,
    Measure.restrict_apply (ht.preimage measurable_massAngle)] at h
  rw [he,← h,Measure.map_apply hp (measurableSet_Iic.prod ht),
    Measure.restrict_apply ((measurableSet_Iic.prod ht).preimage hp)]
  congr 1
  ext x
  simp only [coneCut,mem_inter_iff,mem_preimage,mem_prod]
  tauto

end SarnakK.Hecke

