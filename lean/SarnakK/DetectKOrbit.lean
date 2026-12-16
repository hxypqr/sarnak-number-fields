module

public import SarnakK.DetectKActive

/-! # Commuting torus projections with arbitrary finite orbit averages -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)

variable {I Z : Type} [Fintype I] [Fintype Z] [Nonempty Z]
    {M : ℕ} {f : (I → ℝ) → ℂ} {j : I} {m : ℤ}


def orbit (g : Z → I → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) := 𝔼 z, f (g z+x)

theorem Good.orbit (hf : Good M f) (g : Z → I → ℝ) : Good M (Periodic.orbit g f) := by
  constructor
  · intro i x n
    simp only [Periodic.orbit,← add_assoc,hf.lattice]
  intro x y
  rw [Periodic.orbit,Periodic.orbit,← Finset.expect_sub_distrib]
  apply Periodic.avg_norm
  intro z
  exact (hf.lip _ _).trans_eq (by rw [add_sub_add_left_eq_sub])

omit [Nonempty Z] in
theorem Good.project_orbit (hf : Good M f) (g : Z → I → ℝ) (i : I) (k : ℤ) :
    project i k (Periodic.orbit g f) = Periodic.orbit g (project i k f) := by
  funext x
  let c := (Fintype.card Z:ℂ)⁻¹
  have he : trace i (Periodic.orbit g f) x =
      fun t => ∑ z, c * trace i f (g z+x) t := by
    funext t
    simp only [trace,Periodic.orbit,Fintype.expect_eq_sum_div_card,add_assoc,
      ← Finset.mul_sum,c,div_eq_inv_mul]
  rw [project,he,complex_sum _ _ _ (fun _ => hf.continuous _ _)]
  simp only [Periodic.orbit,project,Fintype.expect_eq_sum_div_card,← Finset.mul_sum,c,div_eq_inv_mul]

omit [Fintype I] in
theorem project_unit (hu : ∀ x, ‖f x‖ ≤ 1) (i : I) (k : ℤ) :
    ∀ x, ‖project i k f x‖ ≤ 1 := by
  intro x
  simp only [project,fourierCoeff,smul_eq_mul]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by rw [probReal_univ,mul_one])
  filter_upwards with z
  rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  exact hu _

omit [Nonempty Z] [Fintype I] in
theorem orbit_zero (g : Z → I → ℝ) (f : (I → ℝ) → ℂ) : orbit g f 0 = 𝔼 z, f (g z) := by
  simp [orbit]

end SarnakK.PrimeTransfer.MarkWave.Periodic
