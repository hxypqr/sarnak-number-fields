module

public import SarnakK.RowBridgeAligned

/-!
# Passing between conditioned block averages and one-site losses
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {μ : Measure (TimedOrbit K)} {V : Type} {m : Ideal (𝓞 K)}

theorem measurableSet_timed_residue (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m) :
    MeasurableSet {y : Y | readIdeal e m hm y.2 = a} := by
  let _ := timed_borel K
  let f (b : 𝓞 K ⧸ m) := if b = a then (1 : ℝ) else 0
  have hc : Continuous (fun y : Y => f (readIdeal e m hm y.2)) :=
    (continuous_readIdeal e m hm f).comp continuous_snd
  have he : {y : Y | readIdeal e m hm y.2 = a} =
      (fun y : Y => f (readIdeal e m hm y.2)) ⁻¹' {(1 : ℝ)} := by
    ext y
    by_cases h : readIdeal e m hm y.2 = a <;> simp [f,h]
  rw [he]
  exact hc.measurable (measurableSet_singleton _)

theorem alignedRead_integrable (e : Coordinates K) (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m)
    {g : Y → ℝ} (hg : Integrable g μ) : Integrable (alignedRead e hm a g) μ := by
  have h := hg.indicator (measurableSet_timed_residue e hm a)
  refine (h.const_mul (Ideal.absNorm m : ℝ)).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : readIdeal e m hm y.2 = a <;> simp [alignedRead,Set.indicator,hy]

set_option maxHeartbeats 800000 in
theorem alignedRead_integral [Fintype V] (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hm : m ≠ ⊥) (a : 𝓞 K ⧸ m) (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m))
    (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i) {g : Y → ℝ} (hg : Integrable g μ) :
    Integrable (alignedRead e hm a (fun y => 𝔼 i, g (timedShift e (v i) y))) μ ∧
    (∫ y, alignedRead e hm a (fun z => 𝔼 i, g (timedShift e (v i) z)) y ∂μ) =
      ∫ y, g y ∂μ := by
  let _ : Fintype (𝓞 K ⧸ m) := Fintype.ofEquiv V E
  let f (i : V) (y : Y) := if readIdeal e m hm y.2 = a + E i then g y else 0
  have hi (i : V) : Integrable (f i) μ := by
    have h := hg.indicator (measurableSet_timed_residue e hm (a + E i))
    refine h.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : readIdeal e m hm y.2 = a + E i <;> simp [f,Set.indicator,hy]
  have hsum : (fun y => ∑ i, f i y) = g := by
    funext y
    rw [Fintype.sum_eq_single (E.symm (readIdeal e m hm y.2 - a))]
    · have ha : a + E (E.symm (readIdeal e m hm y.2 - a)) = readIdeal e m hm y.2 := by
        rw [Equiv.apply_symm_apply]
        abel
      exact ite_eq_left ha.symm
    · intro i hne
      have hn : readIdeal e m hm y.2 ≠ a + E i := by
        intro h
        apply hne
        apply E.injective
        rw [Equiv.apply_symm_apply, h]
        abel
      exact ite_eq_right hn
  let F (i : V) (y : Y) := f i (timedShift e (v i) y)
  have hF (i : V) : Integrable (F i) μ := (hs _).integrable_comp_of_integrable (hi i)
  have hshift (i : V) : (∫ y, F i y ∂μ) = ∫ y, f i y ∂μ := by
    have ha : AEStronglyMeasurable (f i) (μ.map (timedShift e (v i))) :=
      (hs (v i)).map_eq.symm ▸ (hi i).aestronglyMeasurable
    have h := integral_map (hs (v i)).measurable.aemeasurable ha
    rw [(hs (v i)).map_eq] at h
    exact h.symm
  have he : alignedRead e hm a (fun y => 𝔼 i, g (timedShift e (v i) y)) =
      (fun y => ∑ i, F i y) := by
    funext y
    have ht (i : V) : F i y = if readIdeal e m hm y.2 = a then g (timedShift e (v i) y)
        else 0 := by simp only [F,f,timedShift,readIdeal_shiftState,hv,add_left_inj]
    by_cases ha : readIdeal e m hm y.2 = a
    · simp only [alignedRead,ite_eq_left ha,ht,← ideal_quotient_card,← Fintype.card_congr E,
        Fintype.card_mul_expect]
    · simp only [alignedRead,ht,ite_eq_right ha,Finset.sum_const_zero,mul_zero]
  rw [he]
  refine ⟨integrable_finsetSum _ (f := F) (fun i _ => hF i), ?_⟩
  rw [integral_finsetSum _ (f := F) (fun i _ => hF i)]
  simp only [hshift]
  rw [← integral_finsetSum _ (f := f) (fun i _ => hi i)]
  exact congrArg (fun k : Y → ℝ => ∫ y, k y ∂μ) hsum

end SarnakK.OrdinaryLaw
