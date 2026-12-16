module

public import SarnakK.CompactLimit

/-!
# Uniform residue marginals of the stationary compact law

Every translation of a finite residue vector lifts to an integral
translation of the compact state. Averaging these shifts preserves the
integral and makes the residue observable constant. This argument uses
only stationarity of the given finite measure.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical BigOperators ENNReal

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => CompactOrbit K

abbrev CompactResidue (K : Type) [Field K] [NumberField K] (m : ℕ+) :=
  Fin (Module.finrank ℚ K) → ZMod (m : ℕ)

theorem compact_residue_shift (e : Coordinates K) (m : ℕ+) (z : CompactResidue K m) :
    ∃ i : 𝓞 K, ∀ x : Y, (shiftState e i x).2 m = x.2 m + z := by
  let i := e.symm (fun j => ((z j).val : ℤ))
  refine ⟨i, fun x => ?_⟩
  funext j
  change x.2 m j + (e i j : ZMod (m : ℕ)) = x.2 m j + z j
  unfold i
  rw [e.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem compact_residue_measurable (m : ℕ+) (z : CompactResidue K m) :
    MeasurableSet {x : Y | x.2 m = z} := by
  letI := compactOrbit_borel K
  have hc : Continuous (fun x : Y => x.2 m) := (continuous_apply m).comp continuous_snd
  exact (isClosed_eq hc (continuous_const (y := z))).measurableSet

theorem compact_residue_integral (e : Coordinates K) (ν : Measure Y) [IsFiniteMeasure ν]
    (hs : ∀ i, MeasurePreserving (shiftState e i) ν ν) (m : ℕ+)
    (g : CompactResidue K m → ℝ) :
    (∫ x : Y, g (x.2 m) ∂ν) = ν.real Set.univ * (𝔼 y : CompactResidue K m, g y) := by
  letI := compactOrbit_borel K
  let R := CompactResidue K m
  let F (z : R) (x : Y) := g (x.2 m + z)
  have hc : Continuous (fun x : Y => x.2 m) := (continuous_apply m).comp continuous_snd
  have hg : Continuous (fun x : Y => g (x.2 m)) :=
    (show Continuous g from continuous_of_discreteTopology).comp hc
  have hi (z : R) : Integrable (F z) ν := by
    have h : Continuous (fun y : R => g (y + z)) := continuous_of_discreteTopology
    exact (h.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : R) : (∫ x, F z x ∂ν) = ∫ x : Y, g (x.2 m) ∂ν := by
    obtain ⟨i,hi'⟩ := compact_residue_shift e m z
    calc
      _ = ∫ x, g ((shiftState e i x).2 m) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg g (hi' x).symm)
      _ = ∫ x : Y, g (x.2 m) ∂(ν.map (shiftState e i)) :=
        (integral_map (hs i).measurable.aemeasurable hg.measurable.aestronglyMeasurable).symm
      _ = _ := by rw [(hs i).map_eq]
  have hmean (x : Y) : (𝔼 z : R, F z x) = 𝔼 y : R, g y :=
    Fintype.expect_equiv (Equiv.addLeft (x.2 m)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 z : R, (∫ x, F z x ∂ν) := by simp_rw [he, Fintype.expect_const]
    _ = ∫ x, (𝔼 z : R, F z x) ∂ν := by
      simp only [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum _ (f := F) (fun z _ => hi z)]
    _ = _ := by
      simp_rw [hmean]
      rw [integral_const, smul_eq_mul]

theorem compact_residue_atom (e : Coordinates K) (ν : Measure Y) [IsFiniteMeasure ν]
    (hs : ∀ i, MeasurePreserving (shiftState e i) ν ν)
    (m : ℕ+) (z : CompactResidue K m) :
    ν.real {x : Y | x.2 m = z} = ν.real Set.univ / Fintype.card (CompactResidue K m) := by
  let A := {x : Y | x.2 m = z}
  let g (y : CompactResidue K m) := if y = z then (1 : ℝ) else 0
  calc
    _ = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ν := by
      have hA : MeasurableSet A := compact_residue_measurable m z
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x : Y, g (x.2 m) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x.2 m = z <;> simp [A, g, Set.indicator, hx]
    _ = ν.real Set.univ * (𝔼 y : CompactResidue K m, g y) :=
      compact_residue_integral e ν hs m g
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
      simp [g]

theorem compact_residue_probability (e : Coordinates K) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hs : ∀ i, MeasurePreserving (shiftState e i) ν ν)
    (m : ℕ+) (z : CompactResidue K m) :
    ν {x : Y | x.2 m = z} = (Fintype.card (CompactResidue K m) : ℝ≥0∞)⁻¹ := by
  have h := compact_residue_atom e ν hs m z
  rw [probReal_univ, one_div, measureReal_def] at h
  have hc : 0 < (Fintype.card (CompactResidue K m) : ℝ) := by positivity
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν {x : Y | x.2 m = z}), h,
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

end SarnakK.OrdinaryLaw
