module

public import SarnakK.WordProjection
public import SarnakK.FiniteMixture

/-!
# The conditional envelope has exactly the original normalized mean
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable (ν : Measure (TimedOrbit K)) [IsFiniteMeasure ν] (g : TimedOrbit K → ℝ)

def projectedCost (y : Y) : ℝ := |ν[g | predictionField ν] y|

theorem projectedCost_nonneg (y : Y) : 0 ≤ projectedCost ν g y := abs_nonneg _

theorem projectedCost_integrable (hm : 0 < ν.real Set.univ) :
    Integrable (projectedCost ν g) (unitMass ν) :=
  unitMass_integrable hm (integrable_condExp.abs)

theorem projectedCost_mean (hg : ∀ᵐ y ∂ν, 0 ≤ g y) :
    (∫ y, projectedCost ν g y ∂unitMass ν) = ∫ y, g y ∂unitMass ν := by
  have he : projectedCost ν g =ᵐ[ν] ν[g | predictionField ν] := by
    filter_upwards [condExp_nonneg (m := predictionField ν) hg] with y hy
    exact abs_of_nonneg hy
  rw [unitMass_integral,unitMass_integral,integral_congr_ae he,
    integral_condExp (predictionField_le ν)]

theorem projectedCost_dominates {e : Coordinates K} {k : ℕ}
    (B : RowFrame e k) (n : ℕ) (h : FieldExterior ν)
    (S : Set (𝓞 K → ℂ)) (hg : Integrable g ν)
    (hb : ∀ᵐ y ∂ν, ∀ φ ∈ S, signTest B n φ y ≤ g y) :
    ∀ᵐ y ∂unitMass ν, ∀ φ ∈ S, wordTest B n ν φ y ≤ projectedCost ν g y := by
  refine unitMass_ae ?_
  filter_upwards [project_all_words B n ν h S hg hb] with y hy φ hφ
  exact (hy φ hφ).trans (le_abs_self _)

end SarnakK.OrdinaryLaw
