module

public import SarnakK.SeedFiniteBase
public import SarnakK.TimedCylinder

/-!
# Exterior approximation using only finite public information

At stage n, reveal n tests of the time variable, n layers of the
residue tower, and a finite nonempty list of exterior signs. The union
generates all the information used to define the prediction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory ExteriorWindow Seed
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)

abbrev SeedLayer (K : Type) [Field K] [NumberField K] (m : ℕ+) :=
  Fin (Module.finrank ℚ K) → ZMod (m : ℕ)

abbrev SeedCode (K : Type) [Field K] [NumberField K] (n : ℕ) := BaseCode (SeedLayer K) n

def seedObserve (J : ℕ → Finset K) (n : ℕ) (y : Y) : SeedCode K n × (↥(J n) → ℝ) :=
  (baseCode n (timedData K y),fun j => timedSign j.val y)

theorem seedObserve_measurable (J : ℕ → Finset K) (n : ℕ) :
    Measurable (seedObserve J n) :=
  ((baseCode_measurable n).comp (measurable_timedData K)).prodMk
    (measurable_pi_iff.mpr fun j => timedSign_measurable j.val)

theorem seedObserve_mono {J : ℕ → Finset K} (hJ : Monotone J) :
    Monotone (fun n => MeasurableSpace.comap (seedObserve J n) inferInstance) := by
  intro n m h
  let g (z : SeedCode K m × (↥(J m) → ℝ)) : SeedCode K n × (↥(J n) → ℝ) :=
    (restrictCode h z.1,fun j => z.2 ⟨j.val,hJ h j.property⟩)
  have hg : Measurable g :=
    ((restrictCode_measurable h).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply
        (X := fun _ : ↥(J m) => ℝ) ⟨j.val,hJ h j.property⟩).comp measurable_snd)
  exact MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl

theorem seedObserve_generates (J : ℕ → Finset K)
    (hc : ∀ r : K, r ≠ 0 → ∃ n, r ∈ J n) :
    omitting (timedBase K) timedSign 0 ≤ ⨆ n,
      MeasurableSpace.comap (seedObserve J n) inferInstance := by
  let F := fun n => MeasurableSpace.comap (seedObserve J n) inferInstance
  refine sup_le ?_ (iSup_le ?_)
  · have ht : Measurable[⨆ n, F n] (timedData K) := by
      refine @measurable_of_codes Y _ (⨆ n, F n) _ _ _ _ (timedData K) fun n => ?_
      have h : Measurable[F n] (seedObserve J n) := comap_measurable _
      exact (h.mono (le_iSup F n) le_rfl).fst
    exact ht.comap_le
  · intro r
    obtain ⟨n,hn⟩ := hc r.val r.property
    refine le_trans ?_ (le_iSup F n)
    let g (z : SeedCode K n × (↥(J n) → ℝ)) := z.2 ⟨r.val,hn⟩
    have hg : Measurable g :=
      (measurable_pi_apply (X := fun _ : ↥(J n) => ℝ) ⟨r.val,hn⟩).comp measurable_snd
    exact MeasurableSpace.comap_le_comap_of_eq_comp g hg rfl

def seedFunction {J : Finset K} {n : ℕ} (g : SeedCode K n × (↥J → ℝ) → ℝ)
    (x : D × (↥J → ℝ)) : ℝ := g (baseCode n x.1,x.2)

theorem seedFunction_measurable {J : Finset K} {n : ℕ} {g : SeedCode K n × (↥J → ℝ) → ℝ}
    (hg : Measurable g) : Measurable (seedFunction g) :=
  hg.comp (((baseCode_measurable n).comp measurable_fst).prodMk measurable_snd)

theorem finite_seed_approximation (μ : Measure Y) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ (J : Finset K) (n : ℕ) (g : SeedCode K n × (↥J → ℝ) → ℝ),
      0 ∉ J ∧ J.Nonempty ∧ Measurable g ∧ (∀ z, |g z| ≤ 1) ∧
      (∫ y, (seedFunction g (timedData K y,fun j => timedSign j.val y) -
        prediction μ 0 y)^2 ∂μ) < ε := by
  obtain ⟨J,h₀,hne,hJ,hc⟩ := exterior_lists (K := K)
  obtain ⟨n,g,hg,hb,he⟩ := prediction_from_observations μ (seedObserve J)
    (seedObserve_measurable J) (seedObserve_mono hJ) (seedObserve_generates J hc) ε hε
  exact ⟨J n,n,g,h₀ n,hne n,hg,hb,he⟩

end SarnakK.OrdinaryLaw
