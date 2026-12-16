module

public import SarnakK.DetectKTorus

/-!
# One Fourier coefficient detects a large value
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Periodic
open NumberField Malcev Hecke Lifting Interpolation PolynomialSpace
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
local notation "μ" => @haarAddCircle 1 inferInstance

variable {I : Type} [Fintype I] {M : ℕ} {f : (I → ℝ) → ℂ}


variable {B : ℕ} (i : I) (k : ℤ)

omit [Fintype I] in
theorem Axis.preserve {j : I} {l : ℤ} (h : Axis j l f) :
    Axis j l (project i k f) := by
  intro x t
  simp only [project,fourierCoeff,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold trace
  rw [add_right_comm,h]
  ring

namespace Good

variable (h : Good M f)
include h

theorem diff {x y : I → ℝ} {R : ℝ}
    (hh : ∀ t, ‖f (x+t) - f (y+t)‖ ≤ R) :
    ‖project i k f x - project i k f y‖ ≤ R := by
  have hi (v : I → ℝ) : Integrable (fun z => fourier (-k) z * trace i f v z) μ :=
    integrable_circle ((fourier _).continuous.mul (h.continuous i v))
  simp only [project,fourierCoeff,smul_eq_mul]
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le_const (C := R) ?_).trans (by rw [probReal_univ,mul_one])
  filter_upwards with z
  rw [← mul_sub,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  exact hh _

theorem component : Good M (project i k f) := by
  constructor
  · intro j x n
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    refine le_antisymm (h.diff i k ?_) (norm_nonneg _)
    intro y
    rw [add_right_comm,h.lattice,sub_self,norm_zero]
  intro x y
  apply h.diff
  intro t
  simpa only [add_sub_add_right_eq_sub] using h.lip (x+t) (y+t)

theorem select (hB : 4 ≤ B) (hM : M ≤ B) (h0 : (B:ℝ)⁻¹ ≤ ‖f 0‖) :
    ∃ k : ℤ, k.natAbs < B^6 ∧ ((B:ℝ)^8)⁻¹ ≤ ‖project i k f 0‖ := by
  have hb : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hp : 0 < (B:ℝ) := by linarith
  let η := (4*(B:ℝ))⁻¹
  have he : 0 < η := by unfold η; positivity
  have hn : ((M:ℝ)/η)^2 ≤ ((B^6:ℕ):ℝ) := by
    unfold η
    rw [div_inv_eq_mul,Nat.cast_pow,show (B:ℝ)^6 = ((B:ℝ)*((B:ℝ)*B))^2 by ring]
    gcongr
  obtain ⟨l,hl,hh⟩ := common_frequency (fun _ : Unit => trace i f 0)
    (fun _ => 1) (fun _ => h.continuous i _) (fun _ => zero_le_one)
    (fun _ z => by rw [one_mul]; exact h.trace_bound i 0 z) he (by positivity) hn
  refine ⟨l,hl,?_⟩
  simp only [Fintype.sum_unique,h.trace_zero,one_mul,Nat.cast_pow] at hh
  have ha := h0.trans hh
  have hv : ((B:ℝ)^6) * ((B:ℝ)^8)⁻¹ + 2*η ≤ (B:ℝ)⁻¹ := by
    unfold η
    field_simp
    linarith
  exact le_of_mul_le_mul_left (le_of_add_le_add_right (hv.trans ha)) (by positivity)

end Good
end SarnakK.PrimeTransfer.MarkWave.Periodic
