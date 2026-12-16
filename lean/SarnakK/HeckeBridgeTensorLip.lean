module

public import SarnakK.HeckeBridgeTensorGrid

/-!
# A Lipschitz estimate from a single rectangular grid of scalar samples
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

variable {I : Type} [Fintype I] {L : ℕ} {R B : ℝ} {f : (I → ℝ) → ℝ}

def lipCost (d n : ℕ) (R : ℝ) :=
  (d:ℝ) * growth d (2*R) * boxCost d n (R+1)

theorem box_lip (h : OnLines d f) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hb : Sampled d L B f) {x y : I → ℝ} (hx : ‖x‖ ≤ R*L) (hy : ‖y‖ ≤ R*L) :
    |f x - f y| ≤ lipCost d (Fintype.card I) R * B * (‖x-y‖ / L) := by
  by_cases he : x = y
  · simp [he]
  let t := ‖y-x‖
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  let v := t⁻¹ • (y-x)
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
    exact inv_mul_cancel₀ ht.ne'
  have he' : x+t•v = y := by
    change x + t • t⁻¹ • (y-x) = y
    rw [smul_inv_smul₀ ht.ne',add_sub_cancel]
  obtain ⟨P,hP,hP'⟩ := h x v
  have hs (i : ℕ) (hi : i ≤ d) :
      |P.eval (node (stride d L) i)| ≤ boxCost d (Fintype.card I) (R+1) * B := by
    rw [← hP']
    refine box_bound h hl (by positivity) hb ?_
    apply (norm_add_le _ _).trans
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (by unfold node; positivity),add_mul,one_mul]
    exact add_le_add hx (node_small hi)
  have ht' : |t| ≤ (2*R)*L := by
    rw [abs_of_pos ht,mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hy hx)
  have hb' := grid_lip hP hl (by positivity) hs (by simp; positivity : |(0:ℝ)| ≤ (2*R)*L) ht'
  rw [← hP',← hP',zero_smul,add_zero,he',zero_sub,abs_neg,abs_of_pos ht,
    ← mul_assoc (d*growth d (2*R))] at hb'
  rw [norm_sub_rev]
  exact hb'

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
