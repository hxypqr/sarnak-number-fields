module

public import SarnakK.RaisingBridgeVerticalIntegral

/-!
# The polynomial quotient map in the integral central chart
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


open MvPolynomial Horizontal

namespace VerticalLine.RationalCurve

variable {c : VerticalLine M s D} (q : RationalCurve c)

def timePoly (c : VerticalLine M s D) : MvPolynomial (Fin p.dim) ℚ :=
  C (-(c.a:ℚ)⁻¹) * X c.j

def adjustment (i : Fin p.dim) := bind₁ (fun _ => timePoly c) (q.P i)

def pair : Fin p.dim ⊕ Fin p.dim → MvPolynomial (Fin p.dim) ℚ := Sum.elim X q.adjustment

theorem adjustment_eval (x : M.G) (i : Fin p.dim) :
    (q.adjustment i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x) =
      M.law.coord (c.line.z (c.time x)) i := by
  rw [adjustment,rational_substitute,q.eval]
  have he : (timePoly c).eval₂ (algebraMap ℚ ℝ) (M.law.coord x) = c.time x := by
    rw [timePoly,eval₂_mul,eval₂_C,eval₂_X,map_neg,map_inv₀,map_intCast,VerticalLine.time]
    ring
  simp only [he]

theorem pair_eval (x : M.G) :
    (fun k => (q.pair k).eval₂ (algebraMap ℚ ℝ) (M.law.coord x)) =
      Sum.elim (M.law.coord x) (M.law.coord (c.line.z (c.time x))) := by
  funext k
  cases k <;> simp only [pair,Sum.elim_inl,Sum.elim_inr,eval₂_X,q.adjustment_eval]

theorem pair_degree (k) : (q.pair k).totalDegree ≤ s+1 := by
  rcases k with i|i
  · rw [pair,Sum.elim_inl,totalDegree_X]; omega
  have ht : (timePoly c).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
  rw [pair,Sum.elim_inr,adjustment]
  exact (substitution_degree _ (fun _ => ht) _).trans
    (by rw [mul_one]; exact (q.size i).degree.trans (Nat.le_succ _))

end VerticalLine.RationalCurve

namespace VerticalChart

variable {c : VerticalLine M s D} (a : VerticalChart c r) (q : c.RationalCurve)

def projectPoly (i : Fin r) : MvPolynomial (Fin p.dim) ℚ :=
  C (a.scale:ℚ)⁻¹ * bind₁ q.pair (M.law.mulPoly (a.indices.keep i))

theorem project_degree (i) : (a.projectPoly q i).totalDegree ≤ kernelOrder s := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (substitution_degree _ q.pair_degree _).trans (Nat.mul_le_mul_right _
    ((c.size.mul _).degree.trans (Nat.le_succ _)))

theorem project (x : M.G) (i) :
    a.coord (c.π x) i = (a.projectPoly q i).eval₂ (algebraMap ℚ ℝ) (M.law.coord x) := by
  rw [projectPoly,eval₂_mul,eval₂_C,rational_substitute,q.pair_eval,← M.law.mulLaw,
    map_inv₀,map_natCast,inv_mul_eq_div]
  change M.law.coord (c.rep (c.π x)) (a.indices.keep i) / a.scale = _
  rw [c.rep_project]
  rfl

def padPoly := a.indices.pad (fun i => C (a.scale:ℚ) * X i : Fin r → MvPolynomial (Fin r) ℚ)

theorem padPoly_degree (i : Fin p.dim) : (a.padPoly i).totalDegree ≤ 1 := by
  refine a.indices.cases (P := fun i => (a.padPoly i).totalDegree ≤ 1) ?_ ?_ i
  · rw [padPoly,a.indices.pad_skip]; simp
  intro k
  rw [padPoly,a.indices.pad_keep]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem padPoly_eval (x : c.Q) :
    (fun i => (a.padPoly i).eval₂ (algebraMap ℚ ℝ) (a.coord x)) = M.law.coord (c.rep x) := by
  rw [a.coord_rep]
  funext i
  unfold padded padPoly OmitAxis.pad
  split <;> simp [eval₂_mul,eval₂_X]

def jointPoly : Fin p.dim ⊕ Fin p.dim → MvPolynomial (Fin r ⊕ Fin r) ℚ :=
  Sum.elim (fun i => rename Sum.inl (a.padPoly i)) (fun i => rename Sum.inr (a.padPoly i))

theorem jointPoly_degree (i) : (a.jointPoly i).totalDegree ≤ 1 := by
  rcases i with i|i <;> exact (totalDegree_rename_le _ _).trans (a.padPoly_degree i)

theorem joint_eval (x y : c.Q) :
    (fun i => (a.jointPoly i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (a.coord x) (a.coord y))) =
      Sum.elim (M.law.coord (c.rep x)) (M.law.coord (c.rep y)) := by
  funext i
  rcases i with i|i
  · rw [jointPoly,Sum.elim_inl,eval₂_rename]
    exact congrFun (a.padPoly_eval x) i
  rw [jointPoly,Sum.elim_inr,eval₂_rename]
  exact congrFun (a.padPoly_eval y) i

def productPoly (i : Fin p.dim) := bind₁ a.jointPoly (M.law.mulPoly i)
def inversePoly (i : Fin p.dim) := bind₁ a.padPoly (M.law.invPoly i)

def mulPoly (i : Fin r) := bind₁ a.productPoly (a.projectPoly q i)
def invPoly (i : Fin r) := bind₁ a.inversePoly (a.projectPoly q i)

def degree (s : ℕ) := kernelOrder s * (s+1)

theorem mul_degree (i) : (a.mulPoly q i).totalDegree ≤ degree s := by
  have hd (k) : (a.productPoly k).totalDegree ≤ s+1 :=
    (substitution_degree _ a.jointPoly_degree _).trans
      (by rw [mul_one]; exact (c.size.mul k).degree.trans (Nat.le_succ _))
  exact (substitution_degree _ hd _).trans (Nat.mul_le_mul_right _ (a.project_degree q i))

theorem inv_degree (i) : (a.invPoly q i).totalDegree ≤ degree s := by
  have hd (k) : (a.inversePoly k).totalDegree ≤ s+1 :=
    (substitution_degree _ a.padPoly_degree _).trans
      (by rw [mul_one]; exact (c.size.inv k).degree.trans (Nat.le_succ _))
  exact (substitution_degree _ hd _).trans (Nat.mul_le_mul_right _ (a.project_degree q i))

theorem product (x y : c.Q) (i) :
    a.coord (x*y) i = (a.mulPoly q i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (a.coord x) (a.coord y)) := by
  have he : (fun j => (a.productPoly j).eval₂ (algebraMap ℚ ℝ) (Sum.elim (a.coord x) (a.coord y))) =
      M.law.coord (c.rep x*c.rep y) := by
    funext j
    rw [productPoly,rational_substitute,a.joint_eval,M.law.mulLaw]
  rw [mulPoly,rational_substitute,he,← a.project,map_mul c.π,c.project_rep,c.project_rep]

theorem inverse (x : c.Q) (i) :
    a.coord x⁻¹ i = (a.invPoly q i).eval₂ (algebraMap ℚ ℝ) (a.coord x) := by
  have he : (fun j => (a.inversePoly j).eval₂ (algebraMap ℚ ℝ) (a.coord x)) =
      M.law.coord (c.rep x)⁻¹ := by
    funext j
    rw [inversePoly,rational_substitute,a.padPoly_eval,M.law.invLaw]
  rw [invPoly,rational_substitute,he,← a.project,map_inv c.π,c.project_rep]

end VerticalChart
end SarnakK.PrimeTransfer
