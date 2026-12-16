module

public import SarnakK.AnalyticKMassVolume

/-!
# Unfolding the fundamental cone

Each invertible orbit meets the cone exactly once modulo the roots of
unity. Consequently the sum over all units contributes a factor equal
to the torsion order.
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

theorem mass_tsum_cone {E : Type} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (x : V) (z : E) (hz : mixedEmbedding.norm x = 0 → z = 0) :
    ∑' e : (𝓞 K)ˣ, (fundamentalCone K).indicator (fun _ => z) (e • x) =
      torsionOrder K • z := by
  by_cases hx : mixedEmbedding.norm x = 0
  · simp [hz hx]
  obtain ⟨a,ha⟩ := exists_unit_smul_mem hx
  let : Fintype ↥(torsion K) := Fintype.ofFinite ↥(torsion K)
  calc
    _ = ∑' e : (𝓞 K)ˣ, (fundamentalCone K).indicator (fun _ => z) ((e * a) • x) :=
      ((Equiv.mulRight a).tsum_eq _).symm
    _ = ∑' e : (𝓞 K)ˣ, (torsion K : Set (𝓞 K)ˣ).indicator (fun _ => z) e := by
      apply tsum_congr
      intro e
      simp only [mul_smul,indicator,unit_smul_mem_iff_mem_torsion ha,SetLike.mem_coe]
    _ = _ := by
      rw [← tsum_subtype,tsum_fintype,Finset.sum_const,Finset.card_univ,
        torsionOrder,Nat.card_eq_fintype_card]
      rfl

theorem mass_lintegral_unit (e : (𝓞 K)ˣ) (f : V → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in fundamentalCone K, f (e • x) =
      ∫⁻ x, ((fun y => e⁻¹ • y) ⁻¹' fundamentalCone K).indicator f x := by
  rw [← (unit_smul_preserving e).lintegral_comp
    (hf.indicator ((measurableSet_fundamentalCone K).preimage (unit_smul_preserving e⁻¹).measurable)),
    ← lintegral_indicator (measurableSet_fundamentalCone K)]
  simp only [indicator,mem_preimage,inv_smul_smul]

theorem mass_lintegral_unfold (f : V → ℝ≥0∞) (hf : Measurable f)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → f x = 0) :
    ∫⁻ x in fundamentalCone K, ∑' e : (𝓞 K)ˣ, f (e • x) =
      (torsionOrder K : ℝ≥0∞) * ∫⁻ x, f x := by
  let : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let : Countable (𝓞 K)ˣ := _root_.Units.val_injective.countable
  let A (e : (𝓞 K)ˣ) := (fun y : V => e⁻¹ • y) ⁻¹' fundamentalCone K
  have hA (e : (𝓞 K)ˣ) : MeasurableSet (A e) :=
    (measurableSet_fundamentalCone K).preimage (unit_smul_preserving e⁻¹).measurable
  rw [lintegral_tsum (f := fun e : (𝓞 K)ˣ => fun x => f (e • x))
    (fun e => (hf.comp (unit_smul_preserving e).measurable).aemeasurable)]
  simp_rw [mass_lintegral_unit _ f hf]
  rw [← lintegral_tsum (fun e => (hf.indicator (hA e)).aemeasurable),
    ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro x
  exact ((Equiv.inv (𝓞 K)ˣ).tsum_eq
    (fun e => (fundamentalCone K).indicator (fun _ => f x) (e • x))).trans
      ((mass_tsum_cone x (f x) (hz x)).trans (nsmul_eq_mul _ _))

theorem mass_cone_invariant (a : ↥(normOne K)) (f : V → ℝ≥0∞) (hf : Measurable f)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → f x = 0)
    (hu : ∀ (e : (𝓞 K)ˣ) x, f (e • x) = f x) :
    ∫⁻ x in fundamentalCone K, f (a.val.val * x) = ∫⁻ x in fundamentalCone K, f x := by
  let F := (fundamentalCone K).indicator f
  have hF : Measurable F := hf.indicator (measurableSet_fundamentalCone K)
  let g (x : V) := a.val.val * x
  have hg : MeasurePreserving g := normOne_mul_preserving a
  have hg0 (x) (hx : mixedEmbedding.norm x = 0) : F (g x) = 0 := by
    have : mixedEmbedding.norm (g x) = 0 := by rw [show g x = a.val.val * x from rfl,map_mul,hx,mul_zero]
    exact indicator_of_notMem (fun h => (norm_pos_of_mem h).ne' this) f
  have he (x : V) : ∑' e : (𝓞 K)ˣ, F (g (e • x)) = (torsionOrder K : ℝ≥0∞) * f (g x) := by
    rw [← nsmul_eq_mul,← mass_tsum_cone (g x) (f (g x)) (hz _)]
    apply tsum_congr
    intro e
    have hex : g (e • x) = e • g x := by
      unfold g
      rw [unitSMul_smul,unitSMul_smul,mul_left_comm]
    simp only [hex,F,indicator,hu]
  apply (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))
    (ENNReal.natCast_ne_top _)).mp
  change _ * (∫⁻ x in fundamentalCone K, f (g x)) = _
  rw [← lintegral_const_mul _ (show Measurable (fun x => f (g x)) from hf.comp hg.measurable)]
  simp_rw [← he]
  exact (mass_lintegral_unfold (fun x => F (g x)) (hF.comp hg.measurable) hg0).trans
    (congrArg (fun z => (torsionOrder K : ℝ≥0∞) * z)
      ((hg.lintegral_comp hF).trans (lintegral_indicator (measurableSet_fundamentalCone K) f)))

theorem mass_integral_unit (e : (𝓞 K)ˣ) (f : V → ℂ) (hf : Measurable f) :
    ∫ x in fundamentalCone K, f (e • x) =
      ∫ x, ((fun y => e⁻¹ • y) ⁻¹' fundamentalCone K).indicator f x := by
  let g := ((fun y : V => e⁻¹ • y) ⁻¹' fundamentalCone K).indicator f
  have hg : Measurable g :=
    hf.indicator ((measurableSet_fundamentalCone K).preimage (unit_smul_preserving e⁻¹).measurable)
  have h := integral_map (μ := volume) (unit_smul_preserving e).measurable.aemeasurable
    (hg.aestronglyMeasurable : AEStronglyMeasurable g _)
  rw [(unit_smul_preserving e).map_eq] at h
  rw [← integral_indicator (measurableSet_fundamentalCone K),h]
  simp only [g,indicator,mem_preimage,inv_smul_smul]

theorem mass_integral_unfold (f : V → ℂ) (hf : Measurable f) (hi : Integrable f)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → f x = 0) :
    ∫ x in fundamentalCone K, ∑' e : (𝓞 K)ˣ, f (e • x) =
      (torsionOrder K : ℂ) * ∫ x, f x := by
  let : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let : Countable (𝓞 K)ˣ := _root_.Units.val_injective.countable
  let A (e : (𝓞 K)ˣ) := (fun y : V => e⁻¹ • y) ⁻¹' fundamentalCone K
  have hA (e : (𝓞 K)ˣ) : MeasurableSet (A e) :=
    (measurableSet_fundamentalCone K).preimage (unit_smul_preserving e⁻¹).measurable
  have hfin : ∑' e : (𝓞 K)ˣ, ∫⁻ x in fundamentalCone K, ‖f (e • x)‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum (f := fun e : (𝓞 K)ˣ => fun x => ‖f (e • x)‖ₑ)
      (fun e => (hf.comp (unit_smul_preserving e).measurable).enorm.aemeasurable),
      mass_lintegral_unfold (fun x => ‖f x‖ₑ) hf.enorm (fun x hx => by simp [hz x hx])]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hi.2.ne
  rw [integral_tsum (f := fun e : (𝓞 K)ˣ => fun x => f (e • x))
    (fun e => (hf.comp (unit_smul_preserving e).measurable).aestronglyMeasurable) hfin]
  simp_rw [mass_integral_unit _ f hf]
  have hfin' : ∑' e : (𝓞 K)ˣ, ∫⁻ x, ‖(A e).indicator f x‖ₑ ≠ ∞ := by
    simp_rw [mass_lintegral_unit _ (fun x => ‖f x‖ₑ) hf.enorm] at hfin
    simp_rw [enorm_indicator_eq_indicator_enorm]
    exact hfin
  rw [← integral_tsum (f := fun e => (A e).indicator f)
    (fun e => (hf.indicator (hA e)).aestronglyMeasurable) hfin',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact ((Equiv.inv (𝓞 K)ˣ).tsum_eq
    (fun e => (fundamentalCone K).indicator (fun _ => f x) (e • x))).trans
      ((mass_tsum_cone x (f x) (hz x)).trans (nsmul_eq_mul _ _))

end SarnakK.Hecke

