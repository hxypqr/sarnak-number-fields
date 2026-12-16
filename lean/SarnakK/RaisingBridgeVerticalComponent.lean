module

public import SarnakK.RaisingBridgeVerticalTrace

/-!
# Bounded central Fourier components

Projection preserves the original Lipschitz constant, unit norm and
lattice invariance. It also preserves a character already selected
along a different central line.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}

open MeasureTheory AddCircle Vertical
open scoped ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)
local notation "mC" => @haarAddCircle 1 inferInstance

namespace VerticalLine
variable {c : VerticalLine M s D} {L : ℝ} {F : Space p.dim → ℂ}


def component (c : VerticalLine M s D) (k : ℤ) (F : Space p.dim → ℂ)
    (x : Space p.dim) : ℂ := fourierCoeff (c.trace F (M.law.coord.symm x)) k

def Character (c : VerticalLine M s D) (k : ℤ) (F : Space p.dim → ℂ) : Prop :=
  ∀ x t, F (M.law.coord (x*c.line.z t)) = fourier k (t:𝕋) * F (M.law.coord x)

theorem component_eval (c : VerticalLine M s D) (k : ℤ) (F : Space p.dim → ℂ)
    (x : M.G) : c.component k F (M.law.coord x) = fourierCoeff (c.trace F x) k := by
  rw [component,Equiv.symm_apply_apply]

theorem character (c : VerticalLine M s D) (k : ℤ) (hF : p.chart.Observable p.L F) :
    c.Character k (c.component k F) := by
  intro x t
  rw [c.component_eval,c.component_eval,← complex_shift]
  exact congrArg (fun f : 𝕋 → ℂ => fourierCoeff f k) (funext (c.trace_shift hF x t))

theorem Character.zero (h : c.Character 0 F) : c.Fixed F := by
  intro x t
  rw [h,fourier_zero,one_mul]

theorem Character.preserve {s' D' : ℕ} {d : VerticalLine M s' D'} {k : ℤ}
    (h : d.Character k F) (c : VerticalLine M s D) (l : ℤ) :
    d.Character k (c.component l F) := by
  intro x t
  rw [c.component_eval,c.component_eval]
  simp only [fourierCoeff,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold trace
  rw [mul_assoc,d.line.central t,← mul_assoc,h]
  ring

theorem component_unit (c : VerticalLine M s D) (k : ℤ) (hF : p.chart.Observable p.L F)
    (x : Space p.dim) : ‖c.component k F x‖ ≤ 1 := by
  simp only [component,fourierCoeff,smul_eq_mul]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by rw [probReal_univ,mul_one])
  filter_upwards with z
  rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  exact hF.unit _

theorem component_period (c : VerticalLine M s D) (k : ℤ) (hF : p.chart.Observable p.L F)
    (x : M.G) {γ : M.G} (hγ : γ ∈ M.lattice) :
    c.component k F (M.law.coord (x*γ)) = c.component k F (M.law.coord x) := by
  rw [c.component_eval,c.component_eval]
  apply congrArg (fun f : 𝕋 → ℂ => fourierCoeff f k)
  funext z
  unfold trace
  rw [mul_assoc,← c.line.central _ γ,← mul_assoc,M.invariant hF hγ]

theorem Slope.component_dist (h : c.Slope L) (hL : 0 ≤ L) (k : ℤ)
    (hF : p.chart.Observable p.L F) (x y : M.G) :
    ‖c.component k F (M.law.coord x) - c.component k F (M.law.coord y)‖ ≤
      p.L * ‖M.law.coord (x*y⁻¹)‖ := by
  have hi (u : M.G) : Integrable (fun z => fourier (-k) z * c.trace F u z) mC :=
    integrable_circle ((fourier _).continuous.mul (h.continuous hL hF u))
  rw [c.component_eval,c.component_eval]
  simp only [fourierCoeff,smul_eq_mul]
  rw [← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le_const (C := p.L * ‖M.law.coord (x*y⁻¹)‖) ?_).trans
    (by rw [probReal_univ,mul_one])
  filter_upwards with z
  rw [← mul_sub,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  unfold trace
  refine (hF.lip _ _).trans_eq ?_
  rw [c.size.displacement,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

theorem Slope.component (h : c.Slope L) (hL : 0 ≤ L) (k : ℤ)
    (hF : p.chart.Observable p.L F) : p.chart.Observable p.L (c.component k F) := by
  refine ⟨c.component_unit k hF,?_,?_⟩
  · intro i x n
    obtain ⟨y,rfl⟩ := M.law.coord.surjective x
    rw [← c.size.exactAction.power]
    exact c.component_period k hF y (M.axis i n)
  intro u v
  obtain ⟨x,rfl⟩ := M.law.coord.surjective u
  obtain ⟨y,rfl⟩ := M.law.coord.surjective v
  rw [c.size.displacement]
  exact h.component_dist hL k hF x y

end VerticalLine
end SarnakK.PrimeTransfer
