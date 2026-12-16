module

public import SarnakK.AngularVolume
public import SarnakK.CompactBessel

/-!
# A polynomial shell bound for the angular quotient

No choice of a basis for the character group is needed. A mode in
shell n is close to one on the image of the 1/(1+n) neighbourhood.
The lower bound for its Haar mass and orthogonality count all such modes.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace SarnakK.Hecke
open NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]

theorem angHeight_count (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ n : ℕ, Set.Finite {χ : AngQuot K →ₜ* Circle | angHeight χ = n}) ∧
      ∀ n : ℕ, (Set.ncard {χ : AngQuot K →ₜ* Circle | angHeight χ = n} : ℝ) ≤
        C₀ * (1 + (n : ℝ)) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K) := by
  obtain ⟨C,hC,h⟩ := angBall_volume K μ
  have hb (n : ℕ) := CompactFourier.near_one_count μ (angBall_open K n).measurableSet
    (lt_of_lt_of_le (by positivity) (h n))
    {χ : AngQuot K →ₜ* Circle | angHeight χ = n} (by
      intro χ hχ
      change angHeight χ = n at hχ
      rw [← hχ]
      exact angHeight_le χ)
  refine ⟨4/C, by positivity,fun n => (hb n).1,fun n => (hb n).2.trans ?_⟩
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) (h n)).trans ?_
  exact le_of_eq (by field_simp)

end SarnakK.Hecke
