module

public import SarnakK.RaisingBridgeVerticalProjection

/-!
# Uniform bounds for the quotient group operations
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


namespace VerticalChart
variable {c : VerticalLine M s D} (a : VerticalChart c r)

open KernelGrowth

variable {a} {q : c.RationalCurve} {n : ℕ}

structure Bounded (a : VerticalChart c r) (q : c.RationalCurve) (n : ℕ) : Prop where
  growth : Good M s D
  scale : a.scale ≤ D^n
  clear : a.Clear q

def sectionExp (s k : ℕ) := k + (1+(curveHeight s+1)+k*s)
def valueExp (s n : ℕ) := pairExp s (sectionExp s (pairExp s (n+1)))

namespace Bounded
variable (h : a.Bounded q n)

include h

theorem ambient {x : c.Q} (hx : ‖a.coord x‖ ≤ D) :
    ‖M.law.coord (c.rep x)‖ ≤ (D:ℝ)^(n+1) := by
  rw [pow_succ]
  exact (a.rep_size x).trans (mul_le_mul (by exact_mod_cast h.scale) hx (norm_nonneg _)
    (by positivity))

theorem fixed {x : M.G} {k : ℕ} (hx : ‖M.law.coord x‖ ≤ (D:ℝ)^k) :
    ‖M.law.coord (c.fix x)‖ ≤ (D:ℝ)^pairExp s (sectionExp s k) := by
  have ht : |c.time x| ≤ (D:ℝ)^k := by
    rw [VerticalLine.time,abs_div,abs_neg,← Real.norm_eq_abs]
    exact (div_le_self (norm_nonneg _) c.nontrivial).trans ((norm_le_pi_norm _ _).trans hx)
  have hi := q.size_at h.growth ht
  exact h.growth.product (hx.trans (pow_le_pow_right₀ h.growth.one (Nat.le_add_right _ _)))
    (hi.trans (pow_le_pow_right₀ h.growth.one (Nat.le_add_left _ _)))

omit h in
theorem reduce {x : c.Q} {R : ℝ} (hx : ‖M.law.coord (c.rep x)‖ ≤ R) (i : Fin r)
    (a : VerticalChart c r) : |a.coord x i| ≤ R := by
  change |M.law.coord (c.rep x) (a.indices.keep i) / a.scale| ≤ _
  rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ a.scale by positivity),← Real.norm_eq_abs]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast a.pos)).trans
    ((norm_le_pi_norm _ _).trans hx)

theorem mul {x y : c.Q} (hx : ‖a.coord x‖ ≤ D) (hy : ‖a.coord y‖ ≤ D) (i) :
    |a.coord (x*y) i| ≤ (D:ℝ)^valueExp s n := by
  apply reduce
  rw [c.rep_mul]
  exact h.fixed (h.growth.product (h.ambient hx) (h.ambient hy))

theorem inv {x : c.Q} (hx : ‖a.coord x‖ ≤ D) (i) :
    |a.coord x⁻¹ i| ≤ (D:ℝ)^valueExp s n := by
  apply reduce
  rw [c.rep_inv]
  exact h.fixed (h.growth.inverse (h.ambient hx))

end Bounded
end VerticalChart
end SarnakK.PrimeTransfer
