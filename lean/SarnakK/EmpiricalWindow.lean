module

public import SarnakK.OrdinaryStationarity

/-!
# Empirical measures on the ordinary lattice window

Each lattice point contributes the reciprocal of the dilation volume.
This normalization keeps the window mass in the limit and allows empty
windows. A point is counted once for each of its preimages under the
observable.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory
open scoped NumberField Classical ENNReal

variable {K : Type} [Field K] [NumberField K] {X : Type*} [MeasurableSpace X]
  (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ)) (f : 𝓞 K → X)

def empirical (R : ℝ) : Measure X :=
  ENNReal.ofReal (1 / R ^ Module.finrank ℚ K) •
    ∑ n ∈ region e Ω R, Measure.dirac (f n)

theorem empirical_univ (R : ℝ) :
    empirical e Ω f R Set.univ =
      ENNReal.ofReal (((region e Ω R).card : ℝ) / R ^ Module.finrank ℚ K) := by
  have hd (n : 𝓞 K) : Measure.dirac (f n) Set.univ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ _)
  rw [empirical, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp only [hd, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg (region e Ω R).card),
    one_div, mul_comm, div_eq_mul_inv]

instance empirical_finite (R : ℝ) : IsFiniteMeasure (empirical e Ω f R) where
  measure_univ_lt_top := by
    rw [empirical_univ]
    exact ENNReal.ofReal_lt_top

theorem empirical_mass_le {R C : ℝ} (hR : 0 < R)
    (hcard : ((region e Ω R).card : ℝ) ≤ C * R ^ Module.finrank ℚ K) :
    empirical e Ω f R Set.univ ≤ ENNReal.ofReal C := by
  rw [empirical_univ]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hR _)).mpr hcard)

theorem integral_empirical_function [MeasurableSingletonClass X] (R : ℝ) (g : X → ℝ) :
    (∫ x, g x ∂empirical e Ω f R) =
      (∑ n ∈ region e Ω R, g (f n)) / R ^ Module.finrank ℚ K := by
  by_cases hR : 0 < R
  · have hi (n : 𝓞 K) (_ : n ∈ region e Ω R) : Integrable g (Measure.dirac (f n)) :=
      integrable_dirac (by simp)
    have hscale : 0 ≤ 1 / R ^ Module.finrank ℚ K := by positivity
    rw [empirical, integral_smul_measure, ENNReal.toReal_ofReal hscale,
      smul_eq_mul, integral_finsetSum_measure (μ := fun n => Measure.dirac (f n)) (f := g) hi]
    simp only [integral_dirac]
    rw [one_div, mul_comm, div_eq_mul_inv]
  · have he : region e Ω R = ∅ := by simp [region, hR]
    simp [empirical, he]

theorem integral_empirical [TopologicalSpace X] [BorelSpace X] [T2Space X]
    (R : ℝ) (g : C(X, ℝ)) :
    (∫ x, g x ∂empirical e Ω f R) =
      (∑ n ∈ region e Ω R, g (f n)) / R ^ Module.finrank ℚ K :=
  integral_empirical_function e Ω f R g

end SarnakK.OrdinaryLaw
