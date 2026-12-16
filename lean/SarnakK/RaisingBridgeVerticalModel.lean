module

public import SarnakK.RaisingBridgeVerticalSize

/-!
# A one-dimensional central quotient with controlled height

The lattice in the quotient may be a sublattice of the projected
lattice. Every one of its points lifts to an integral representative,
which is the direction needed for the descent of observables.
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

open MvPolynomial VerticalLine.RationalCurve

structure VerticalModel (c : VerticalLine M s D) (r m E : ℕ) where
  base : Presentation
  N : Realization base
  dim : base.dim = r
  size : NilSize N m E
  π : M.G →* N.G
  rep : N.G → M.G
  right : ∀ y, π (rep y) = y
  fibre : ∀ x, ∃ t, rep (π x) = x*c.line.z t
  integral : ∀ y ∈ N.lattice, rep y ∈ M.lattice
  poly : Fin base.dim → MvPolynomial (Fin p.dim) ℝ
  degree : ∀ j, (poly j).totalDegree ≤ m
  project : ∀ x j, N.law.coord (π x) j = eval (M.law.coord x) (poly j)
  lip : ∀ y, p.L * ‖M.law.coord (rep y)‖ ≤ base.L * ‖N.law.coord y‖

namespace VerticalChart

def modelOrder (r s n : ℕ) := kernelOrder s + cost s n * chainSize r (degree s)

variable {c : VerticalLine M s D} {a : VerticalChart c r} {q : c.RationalCurve} {n : ℕ}

set_option maxHeartbeats 600000 in
theorem Bounded.model (h : a.Bounded q n) (ht : Ready r s D) :
    Nonempty (VerticalModel c r (modelOrder r s n) (D^modelOrder r s n)) := by
  have hd : 0 < D := le_trans (by decide) ht.two
  have hz : 0 < cost s n := by unfold cost; omega
  have hs : chainSize r (degree s) ≤ modelOrder r s n :=
    (Nat.le_mul_of_pos_left _ hz).trans (Nat.le_add_left _ _)
  have he : (D^cost s n)^chainSize r (degree s) ≤ D^modelOrder r s n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (Nat.le_add_left _ _)
  let A := h.group ht
  let L := (D:ℝ)^(n+1)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨A.presentation L hL,A.realization L hL,rfl,(h.size ht).mono hs he,
    c.π,c.rep,c.project_rep,fun x => ⟨_,c.rep_project x⟩,?_,
    fun i => MvPolynomial.map (algebraMap ℚ ℝ) (a.projectPoly q i),?_,?_,?_⟩
  · intro y hy
    exact a.rep_integral (A.closure_integral (h.integral ht) hy)
  · intro i
    exact Finset.sup_le fun _ hm =>
      (le_totalDegree (support_map_subset _ _ hm)).trans
        ((a.project_degree q i).trans (Nat.le_add_right _ _))
  · intro x i
    rw [eval_map]
    exact a.project q x i
  intro y
  change p.L * ‖M.law.coord (c.rep y)‖ ≤ (D:ℝ)^(n+1) * ‖a.coord y‖
  rw [pow_succ',mul_assoc]
  exact mul_le_mul c.size.lip ((a.rep_size y).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.scale) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)

end VerticalChart

namespace VerticalLine

def order (r s : ℕ) := VerticalChart.modelOrder r s (scaleDegree r s)

theorem model (c : VerticalLine M s D) (hr : p.dim = r+1) (ht : VerticalChart.Ready r s D) :
    Nonempty (VerticalModel c r (order r s) (D^order r s)) := by
  have hg : KernelGrowth.Good M s D :=
    ⟨c.size,ht.two,ht.degree,by rw [hr]; exact ht.card⟩
  obtain ⟨q⟩ := c.rational hg ht.interpolation
  have h : (q.chart hr).Bounded q (scaleDegree r s) :=
    ⟨hg,q.chart_bound (le_trans (by decide) ht.two) hr,rfl⟩
  exact h.model ht

end VerticalLine
end SarnakK.PrimeTransfer
