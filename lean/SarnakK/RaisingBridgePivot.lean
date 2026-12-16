module

public import SarnakK.RaisingBridgeChain

/-!
# Solving the last active horizontal coordinate

At a pivot j, the character is affine in coordinate j and independent
of all later coordinates. This follows by changing those coordinates
one at a time using the real generator lines.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev PowerPath MvPolynomial
open scoped Classical

variable {p : Presentation} {M : Realization p} {s D : ℕ}

theorem NilSize.line_before (_h : NilSize M s D) {j i : Fin p.dim} (hi : i < j)
    (t : ℝ) : M.law.coord (line M j t) i = 0 := by
  rw [line_eq]
  exact p.chart.earlier j i hi 0 t

theorem NilSize.line_self (_h : NilSize M s D) (j : Fin p.dim) (t : ℝ) :
    M.law.coord (line M j t) j = t := by
  rw [line_eq]
  simpa only [Chart.shift,Pi.zero_apply,zero_add] using p.chart.diagonal j 0 t

theorem NilSize.change_axis (h : NilSize M s D) (x : M.G) (j : Fin p.dim) (t : ℝ) :
    (∀ i, i < j → M.law.coord (x * line M j t) i = M.law.coord x i) ∧
    M.law.coord (x * line M j t) j = M.law.coord x j + t := by
  constructor
  · intro i hi
    rw [h.chain.add _ _ i (.inr fun k hk => h.line_before (hk.trans hi) _),
      h.line_before hi,add_zero]
  rw [h.chain.add _ _ j (.inr fun i hi => h.line_before hi _),h.line_self]

namespace HorizontalForm

variable (w : HorizontalForm M s D)

structure Pivot (j : Fin p.dim) : Prop where
  active : w.coefficient j ≠ 0
  last : ∀ i, j < i → w.coefficient i = 0

def kernel : Subgroup M.G where
  carrier := {x | w.value x = 0}
  one_mem' := w.value_one
  mul_mem' := by
    intro x y hx hy
    exact (w.value_add x y).trans (by rw [show w.value x = 0 from hx,show w.value y = 0 from hy,add_zero])
  inv_mem' := by
    intro x hx
    exact (w.value_inv x).trans (by rw [show w.value x = 0 from hx,neg_zero])

theorem pivot_exists (h : NilSize M s D) : ∃ i, w.Pivot i := by
  obtain ⟨i,hi,hh⟩ := w.last_pivot h
  exact ⟨i,hi,hh⟩

variable {w} {j : Fin p.dim}

theorem Pivot.agree (hj : w.Pivot j) (h : NilSize M s D) {x y : M.G}
    (he : ∀ i, i ≤ j → M.law.coord x i = M.law.coord y i) : w.value x = w.value y := by
  have step (k : ℕ) : ∃ z : M.G, w.value z = w.value x ∧
      ∀ i : Fin p.dim, i ≤ j ∨ i.val < k → M.law.coord z i = M.law.coord y i := by
    induction k with
    | zero => exact ⟨x,rfl,fun i hi => he i (hi.resolve_right (by omega))⟩
    | succ k ih =>
      obtain ⟨z,hz,ha⟩ := ih
      by_cases hk : j.val < k ∧ k < p.dim
      · let i : Fin p.dim := ⟨k,hk.2⟩
        let t := M.law.coord y i - M.law.coord z i
        obtain ⟨hl,hr⟩ := h.change_axis z i t
        refine ⟨z * line M i t,?_,?_⟩
        · rw [w.value_add,w.value_line h,hj.last i hk.1,Int.cast_zero,mul_zero,add_zero,hz]
        intro l hle
        rcases lt_or_eq_of_le (show l ≤ i by change l.val ≤ k; omega) with hu|hu
        · rw [hl l hu]
          exact ha l (.inr hu)
        rw [hu,hr]
        unfold t
        ring
      exact ⟨z,hz,fun i hi => ha i (by omega)⟩
  obtain ⟨z,hz,ha⟩ := step p.dim
  have hzy := M.law.coord.injective (funext fun i => ha i (.inr i.isLt))
  exact hz.symm.trans (congrArg w.value hzy)

theorem Pivot.affine (hj : w.Pivot j) (h : NilSize M s D) {x y : M.G}
    (he : ∀ i, i < j → M.law.coord x i = M.law.coord y i) :
    w.value y = w.value x + (M.law.coord y j - M.law.coord x j)*(w.coefficient j:ℝ) := by
  let t := M.law.coord y j - M.law.coord x j
  obtain ⟨hl,hr⟩ := h.change_axis x j t
  have ha : w.value (x * line M j t) = w.value y := by
    apply hj.agree h
    intro i hi
    rcases lt_or_eq_of_le hi with hi|rfl
    · exact (hl i hi).trans (he i hi)
    rw [hr]
    unfold t
    ring
  rw [w.value_add,w.value_line h] at ha
  exact ha.symm

theorem Pivot.determine (hj : w.Pivot j) (h : NilSize M s D) {x y : M.G}
    (hx : x ∈ w.kernel) (hy : y ∈ w.kernel)
    (he : ∀ i, i < j → M.law.coord x i = M.law.coord y i) :
    M.law.coord x j = M.law.coord y j := by
  have hh := hj.affine h he
  rw [show w.value x = 0 from hx,show w.value y = 0 from hy,zero_add] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right
    (Int.cast_ne_zero.mpr hj.active))).symm

theorem Pivot.correct (hj : w.Pivot j) (h : NilSize M s D)
    (v : Space p.dim) (hv : v j = 0) (x : M.G)
    (he : ∀ i, i < j → M.law.coord x i = v i)
    (ht : M.law.coord x j = -eval v w.realPoly / (w.coefficient j:ℝ)) :
    x ∈ w.kernel := by
  have hh := hj.affine h (x := M.law.coord.symm v) (y := x)
    (fun i hi => by rw [Equiv.apply_symm_apply,he i hi])
  have hv' : w.value (M.law.coord.symm v) = eval v w.realPoly := by
    rw [value,Equiv.apply_symm_apply]
  rw [hv',ht,Equiv.apply_symm_apply,hv,sub_zero,div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hj.active),
    add_neg_cancel] at hh
  exact hh

end HorizontalForm
end SarnakK.PrimeTransfer
