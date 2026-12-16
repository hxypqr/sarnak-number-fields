module

public import SarnakK.RaisingBridgeVerticalLine

/-!
# Triangular group coordinates on the central quotient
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


structure VerticalChart (c : VerticalLine M s D) (r : ℕ) where
  indices : OmitAxis c.j r
  scale : ℕ
  pos : 0 < scale

namespace VerticalChart
variable {c : VerticalLine M s D} (a : VerticalChart c r)

def read (y : c.Q) (i : Fin r) := M.law.coord (c.rep y) (a.indices.keep i) / a.scale

def padded (v : Space r) := a.indices.pad (fun i => a.scale*v i)

def sectionAt (v : Space r) : M.G := M.law.coord.symm (a.padded v)

theorem section_coord (v : Space r) : M.law.coord (a.sectionAt v) = a.padded v :=
  M.law.coord.apply_symm_apply _

theorem section_rep (v : Space r) : c.rep (c.π (a.sectionAt v)) = a.sectionAt v := by
  rw [c.rep_project]
  apply c.fixed
  rw [a.section_coord,padded,a.indices.pad_skip]

theorem read_section (v : Space r) : a.read (c.π (a.sectionAt v)) = v := by
  funext i
  rw [read,a.section_rep,a.section_coord,padded,a.indices.pad_keep,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.pos.ne')]

theorem section_read (y : c.Q) : a.sectionAt (a.read y) = c.rep y := by
  apply M.law.coord.injective
  rw [a.section_coord]
  funext k
  refine a.indices.cases (P := fun l => a.padded (a.read y) l = M.law.coord (c.rep y) l) ?_ ?_ k
  · rw [padded,a.indices.pad_skip,c.rep_pivot]
  intro i
  rw [padded,a.indices.pad_keep,read,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.pos.ne')]

def coord : c.Q ≃ Space r where
  toFun := a.read
  invFun := c.π ∘ a.sectionAt
  left_inv y := by rw [Function.comp_apply,a.section_read,c.project_rep]
  right_inv := a.read_section

theorem coord_rep (y : c.Q) : M.law.coord (c.rep y) = a.padded (a.coord y) := by
  change M.law.coord (c.rep y) = a.padded (a.read y)
  rw [← a.section_coord,a.section_read]

theorem coord_val (y : c.Q) (i : Fin r) :
    M.law.coord (c.rep y) (a.indices.keep i) = a.scale * a.coord y i := by
  rw [a.coord_rep,padded,a.indices.pad_keep]

theorem before (y : c.Q) (i : Fin r) (hy : ∀ l, l < i → a.coord y l = 0) :
    ∀ k, k < a.indices.keep i → M.law.coord (c.rep y) k = 0 := by
  intro k
  refine a.indices.cases (P := fun l => l < a.indices.keep i → M.law.coord (c.rep y) l = 0)
    (fun _ => c.rep_pivot _) ?_ k
  intro l hl
  rw [a.coord_val,hy l (a.indices.keep.lt_iff_lt.mp hl),mul_zero]

theorem sum_coordinate (y z : c.Q) (k : Fin p.dim)
    (h : (∀ i, i < k → M.law.coord (c.rep y) i = 0) ∨
         (∀ i, i < k → M.law.coord (c.rep z) i = 0)) :
    M.law.coord (c.rep (y*z)) k =
      M.law.coord (c.rep y) k + M.law.coord (c.rep z) k := by
  rw [c.rep_mul]
  have he := c.size.chain.add (c.rep y) (c.rep z) k h
  rcases le_or_gt c.j k with hj|hj
  · have hz : M.law.coord (c.rep y*c.rep z) c.j = 0 := by
      rw [c.size.chain.add _ _ _ (h.imp (fun hh l hl => hh l (hl.trans_le hj))
        (fun hh l hl => hh l (hl.trans_le hj))),c.rep_pivot,c.rep_pivot,add_zero]
    rw [c.fixed hz,he]
  rw [VerticalLine.fix,c.size.chain.add _ _ _
    (.inr fun l hl => c.low l (hl.trans hj) _),c.low k hj,add_zero,he]

theorem chain : ChainLaw a.coord := by
  refine ⟨?_,?_⟩
  · funext i
    change M.law.coord (c.rep 1) (a.indices.keep i) / a.scale = 0
    rw [c.rep_one,c.size.identity,Pi.zero_apply,zero_div]
  intro y z i h
  have he := sum_coordinate (c := c) y z (a.indices.keep i) (h.imp (a.before y i) (a.before z i))
  change M.law.coord (c.rep (y*z)) (a.indices.keep i) / a.scale =
    M.law.coord (c.rep y) (a.indices.keep i) / a.scale +
    M.law.coord (c.rep z) (a.indices.keep i) / a.scale
  rw [he,add_div]

theorem rep_size (y : c.Q) :
    ‖M.law.coord (c.rep y)‖ ≤ (a.scale:ℝ) * ‖a.coord y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  refine a.indices.cases (P := fun l => ‖M.law.coord (c.rep y) l‖ ≤
    (a.scale:ℝ) * ‖a.coord y‖) ?_ ?_ k
  · rw [c.rep_pivot,norm_zero]; positivity
  intro i
  rw [a.coord_val,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)

end VerticalChart
end SarnakK.PrimeTransfer
