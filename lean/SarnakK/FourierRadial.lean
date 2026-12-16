module

public import SarnakK.CompactFourier
public import SarnakK.MellinRadial

/-!
# Radial differentiation of compact Fourier coefficients

Smoothness is measured in the uniform norm on the angular variable.
Each coefficient is a continuous real-linear functional, so the chain
rule commutes with any finite number of radial differentiations.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory
open scoped ContDiff

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]

def radialMap (F : ℝ → C(G, ℂ)) (x : ℝ) : C(G, ℂ) := x • deriv F x

omit [CommGroup G] in
theorem radialMap_smooth (F : ℝ → C(G, ℂ)) (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ContDiff ℝ ∞ (radialMap^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_id.smul (contDiff_infty_iff_deriv.mp ih).2

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

def coeffCLM (χ : G →ₜ* Circle) : C(G, ℂ) →L[ℝ] ℂ :=
  ((innerSL ℂ (ContinuousMap.toLp 2 μ ℂ (wave χ))).comp
    (ContinuousMap.toLp 2 μ ℂ)).restrictScalars ℝ

theorem coeffCLM_apply (χ : G →ₜ* Circle) (f : C(G, ℂ)) :
    coeffCLM μ χ f = coeff μ f χ := by
  change inner ℂ (ContinuousMap.toLp 2 μ ℂ (wave χ)) (ContinuousMap.toLp 2 μ ℂ f) = _
  rw [ContinuousMap.inner_toLp, coeff]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem coeff_smooth (F : ℝ → C(G, ℂ)) (hF : ContDiff ℝ ∞ F) (χ : G →ₜ* Circle) :
    ContDiff ℝ ∞ (fun x => coeff μ (F x) χ) := by
  simp_rw [← coeffCLM_apply]
  exact (coeffCLM μ χ).contDiff.comp hF

theorem coeff_deriv (F : ℝ → C(G, ℂ)) (hF : ContDiff ℝ ∞ F) (χ : G →ₜ* Circle) (t : ℝ) :
    deriv (fun x => coeff μ (F x) χ) t = coeff μ (deriv F t) χ := by
  simp_rw [← coeffCLM_apply]
  exact ((coeffCLM μ χ).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_infty_iff_deriv.mp hF).1 t).hasDerivAt).deriv

theorem coeff_radial (F : ℝ → C(G, ℂ)) (hF : ContDiff ℝ ∞ F) (χ : G →ₜ* Circle) (k : ℕ) :
    Hecke.radial^[k] (fun x => coeff μ (F x) χ) =
      fun x => coeff μ (radialMap^[k] F x) χ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    rw [Hecke.radial, coeff_deriv μ _ (radialMap_smooth F hF k) χ x, radialMap]
    simp only [← coeffCLM_apply, map_smul]

end SarnakK.CompactFourier
