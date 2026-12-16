module

public import SarnakK.EdgeParseval

/-!
# An overlap lower bound from mass, support and a translation modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CommGroup G] [IsTopologicalGroup G] in
theorem kernel_floor [IsFiniteMeasure μ] {k : C(G,ℂ)} (hk : Kernel μ k)
    {S : Set G} (hS : MeasurableSet S) (hs : ∀ t, k t ≠ 0 → t ∈ S)
    {p : ℝ} (hp : 0 ≤ p) (hm : μ.real S * p ≤ 1) :
    p ≤ ∫ t, ‖k t‖^2 ∂μ := by
  have hi : Integrable (fun t => ‖k t‖^2) μ :=
    (k.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun t => 2*p*‖k t‖) μ :=
    (continuous_const.mul k.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu := (integrable_const (μ:=μ) (p^2)).indicator hS
  have h : ∀ t, 2*p*‖k t‖ ≤ ‖k t‖^2 + S.indicator (fun _ => p^2) t := by
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      nlinarith [sq_nonneg (‖k t‖-p)]
    · rw [Set.indicator_of_notMem ht,not_not.mp (mt (hs t) ht)]
      simp
  have he := integral_mono hj (hi.add hu) h
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,hk.mass,integral_add hi hu,integral_indicator hS,
    setIntegral_const,smul_eq_mul] at he
  nlinarith [mul_le_mul_of_nonneg_right hm hp]

omit [IsProbabilityMeasure μ] in
theorem overlap_floor [IsFiniteMeasure μ] {k : C(G,ℂ)} (hk : Kernel μ k)
    {p E : ℝ} (hp : p ≤ ∫ t, ‖k t‖^2 ∂μ)
    (x y : G) (h : ∀ t, ‖k t‖ ≤ ‖k ((y⁻¹*x)*t)‖ + E) :
    p - E ≤ autocorr μ k x y := by
  unfold autocorr
  rw [← integral_mul_left_eq_self (μ:=μ) _ x]
  simp only [← mul_assoc,inv_mul_cancel,one_mul]
  have hi : Integrable (fun t => ‖k t‖ * ‖k (y⁻¹*x*t)‖) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have hj : Integrable (fun t => ‖k t‖*E) μ :=
    (k.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ∀ t, ‖k t‖^2 ≤ ‖k t‖ * ‖k (y⁻¹*x*t)‖ + ‖k t‖*E := by
    intro t
    rw [sq,← mul_add]
    exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
  have ht := hp.trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    sq_nonneg _) (hi.add hj) (Filter.Eventually.of_forall he))
  simp only [Pi.add_apply] at ht
  rw [integral_add hi hj,integral_mul_const,hk.mass,one_mul] at ht
  exact sub_le_iff_le_add.mpr ht

end SarnakK.Frequency
