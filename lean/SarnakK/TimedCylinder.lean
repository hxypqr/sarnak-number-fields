module

public import SarnakK.PredictionLaw

/-!
# Finite exterior observations for the timed law

Keep the time and every residue at each stage. Read increasingly many
signs, leaving out the origin. Lévy's upward theorem and dominated
convergence give mean square approximation. Factorization through the
observation and clipping give a function bounded on its whole domain.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical

private def cylinderClip (t : ℝ) : ℝ := max (-1) (min 1 t)

private theorem continuous_cylinderClip : Continuous cylinderClip := by
  unfold cylinderClip
  fun_prop

private theorem abs_cylinderClip (t : ℝ) : |cylinderClip t| ≤ 1 := by
  unfold cylinderClip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem cylinderClip_eq {t : ℝ} (ht : |t| ≤ 1) : cylinderClip t = t := by
  unfold cylinderClip
  rw [min_eq_right (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]

private theorem filtration_square_fit {X : Type} [m : MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ℱ : Filtration ℕ m) (P : X → ℝ)
    (hi : Integrable P μ) (hm : StronglyMeasurable[⨆ n, ℱ n] P)
    (hb : ∀ᵐ x ∂μ, |P x| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, Integrable (fun x => (P x - cylinderClip (μ[P | ℱ n] x)) ^ 2) μ ∧
      (∫ x, (P x - cylinderClip (μ[P | ℱ n] x)) ^ 2 ∂μ) < ε := by
  let err (n : ℕ) (x : X) := (P x - cylinderClip (μ[P | ℱ n] x)) ^ 2
  have hP : Measurable P := (hm.mono (iSup_le fun n => ℱ.le n)).measurable
  have hmeas (n : ℕ) : AEStronglyMeasurable (err n) μ := by
    have hF : StronglyMeasurable[ℱ n] (μ[P | ℱ n]) := stronglyMeasurable_condExp
    have hG : Measurable (fun x => cylinderClip (μ[P | ℱ n] x)) :=
      continuous_cylinderClip.measurable.comp (hF.mono (ℱ.le n)).measurable
    change AEStronglyMeasurable (fun x => (P x - cylinderClip (μ[P | ℱ n] x)) ^ 2) μ
    simp only [sq]
    exact ((hP.sub hG).mul (hP.sub hG)).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖err n x‖ ≤ (4 : ℝ) := by
    filter_upwards [hb] with x hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (abs_cylinderClip (μ[P | ℱ n] x))
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    unfold err
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_trans (b := (2 : ℝ) ^ 2) (sq_le_sq' (by linarith) (by linarith)) (by norm_num)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => err n x) atTop (𝓝 0) := by
    filter_upwards [hi.tendsto_ae_condExp (ℱ := ℱ) hm, hb] with x hx hx'
    have hc := (continuous_cylinderClip.tendsto _).comp hx
    rw [cylinderClip_eq hx'] at hc
    have hs : Tendsto (fun n => P x - cylinderClip (μ[P | ℱ n] x)) atTop
        (𝓝 (P x - P x)) := tendsto_const_nhds.sub hc
    simpa only [err, sub_self, zero_pow (by decide : 2 ≠ 0)] using hs.pow 2
  have hconst := integrable_const (μ := μ) (4 : ℝ)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (F := err)
    (f := fun _ => (0 : ℝ)) (fun _ => (4 : ℝ)) hmeas hconst hdom hlim
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  exact ⟨n, hconst.mono' (hmeas n) (hdom n), hn⟩

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)

private theorem exterior_exhaustion :
    ∃ J : ℕ → Finset K, (∀ n, 0 ∉ J n) ∧ Monotone J ∧
      ∀ r : K, r ≠ 0 → ∃ n, r ∈ J n := by
  letI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨φ, hφ⟩ := exists_surjective_nat K
  refine ⟨fun n => ((Finset.range n).image φ).erase 0, fun n => Finset.notMem_erase _ _, ?_, ?_⟩
  · intro n m hnm r hr
    obtain ⟨hr₀, hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
    exact Finset.mem_erase.mpr ⟨hr₀, Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm), rfl⟩⟩
  · intro r hr
    obtain ⟨i, hi⟩ := hφ r
    exact ⟨i + 1, Finset.mem_erase.mpr ⟨hr, Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩⟩⟩

private def cylinderQuery (J : Finset K) (x : Y) : D × (↥J → ℝ) :=
  (timedData K x, fun j => timedSign j.val x)

private def cylinderFiltration (J : ℕ → Finset K) (hJ : Monotone J) :
    Filtration ℕ (inferInstance : MeasurableSpace Y) where
  seq n := MeasurableSpace.comap (cylinderQuery (J n)) inferInstance
  mono' := by
    intro n m hnm
    let g (z : D × (↥(J m) → ℝ)) : D × (↥(J n) → ℝ) :=
      (z.1, fun j => z.2 ⟨j.val, hJ hnm j.property⟩)
    have hg : Measurable g := by
      unfold g
      refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j => ?_)
      exact (measurable_pi_apply (X := fun _ : ↥(J m) => ℝ)
        ⟨j.val, hJ hnm j.property⟩).comp measurable_snd
    exact MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl
  le' n := by
    have hq : Measurable (cylinderQuery (J n)) := by
      unfold cylinderQuery
      exact (measurable_timedData K).prodMk
        (measurable_pi_iff.mpr fun j => timedSign_measurable j.val)
    exact hq.comap_le

private theorem exterior_le_cylinder {J : ℕ → Finset K} (hJ : Monotone J)
    (hc : ∀ r : K, r ≠ 0 → ∃ n, r ∈ J n) :
    omitting (timedBase K) timedSign 0 ≤ ⨆ n, cylinderFiltration J hJ n := by
  refine sup_le (le_trans ?_ (le_iSup (fun n => cylinderFiltration J hJ n) 0)) (iSup_le ?_)
  · change MeasurableSpace.comap (timedData K) inferInstance ≤
      MeasurableSpace.comap (cylinderQuery (J 0)) inferInstance
    exact MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  · intro r
    obtain ⟨n, hn⟩ := hc r.val r.property
    refine le_trans ?_ (le_iSup (fun n => cylinderFiltration J hJ n) n)
    change (borel ℝ).comap (timedSign r.val) ≤
      MeasurableSpace.comap (cylinderQuery (J n)) inferInstance
    let g (z : D × (↥(J n) → ℝ)) := z.2 ⟨r.val, hn⟩
    have hg : Measurable g :=
      (measurable_pi_apply (X := fun _ : ↥(J n) => ℝ) ⟨r.val, hn⟩).comp measurable_snd
    exact MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl

/-- The exterior prediction admits arbitrarily close bounded mean-square
approximations using the base and a finite set of nonzero sign coordinates. -/
theorem prediction_cylinder (μ : Measure Y) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ J : Finset K, 0 ∉ J ∧ ∃ f : (D × (↥J → ℝ)) → ℝ,
      Measurable f ∧ (∀ z, |f z| ≤ 1) ∧
      Integrable (fun x => (prediction μ 0 x -
        f (timedData K x, fun j => timedSign j.val x)) ^ 2) μ ∧
      (∫ x, (prediction μ 0 x - f (timedData K x, fun j => timedSign j.val x)) ^ 2 ∂μ) < ε := by
  obtain ⟨J, h₀, hJ, hc⟩ := exterior_exhaustion (K := K)
  let ℱ := cylinderFiltration J hJ
  let M := omitting (timedBase K) timedSign 0
  have hm : StronglyMeasurable[M] (prediction μ 0) := stronglyMeasurable_condExp
  have hb : ∀ᵐ x ∂μ, |prediction μ 0 x| ≤ 1 := by
    have hle : M ≤ (inferInstance : MeasurableSpace Y) :=
      omitting_le (timedBase_le K) timedSign_measurable 0
    have hi := timedSign_integrable μ 0
    have hx (x : Y) : |timedSign 0 x| ≤ 1 := abs_readSign_le 0 x.2
    have hl := condExp_mono (m := M) (integrable_const (-1 : ℝ)) hi
      (Eventually.of_forall fun x => (abs_le.mp (hx x)).1)
    have hu := condExp_mono (m := M) hi (integrable_const (1 : ℝ))
      (Eventually.of_forall fun x => (abs_le.mp (hx x)).2)
    rw [condExp_const hle] at hl hu
    filter_upwards [hl, hu] with x h₁ h₂
    exact abs_le.mpr ⟨h₁, h₂⟩
  obtain ⟨n, hi, hn⟩ := filtration_square_fit μ ℱ (prediction μ 0)
    integrable_condExp (hm.mono (exterior_le_cylinder hJ hc)) hb ε hε
  have hF : StronglyMeasurable[MeasurableSpace.comap (cylinderQuery (J n)) inferInstance]
      (μ[prediction μ 0 | ℱ n]) := stronglyMeasurable_condExp
  obtain ⟨g, hg, he⟩ := hF.exists_eq_measurable_comp
  rw [he] at hi hn
  exact ⟨J n, h₀ n, cylinderClip ∘ g, continuous_cylinderClip.measurable.comp hg.measurable,
    fun z => abs_cylinderClip (g z), hi, hn⟩

end SarnakK.OrdinaryLaw
