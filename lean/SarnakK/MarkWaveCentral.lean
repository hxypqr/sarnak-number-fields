module

public import SarnakK.MarkWaveTopWeight
public import SarnakK.MarkWaveExact
public import SarnakK.HeckeBridgeCentralLine
public import SarnakK.RaisingBridgeNilFamily

/-!
# Real central lines in the highest graded coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open MvPolynomial PrimeTransfer PrimeTransfer.MarkWave.Lifting
open scoped Classical BigOperators

namespace GradedGroup

variable {G : Type} [Group G] {r : ℕ} (M : GradedGroup G r)

def Highest (x : G) : Prop :=
  ∀ j, M.coord x j ≠ 0 → ∀ i, M.weight i ≤ M.weight j

theorem mul_coordinate (h₀ : M.coord 1 = 0) {x y : G} {i : Fin r}
    (h : (∀ j, M.coord x j ≠ 0 → M.weight i ≤ M.weight j) ∨
      (∀ j, M.coord y j ≠ 0 → M.weight i ≤ M.weight j)) :
    M.coord (x*y) i = M.coord x i + M.coord y i := by
  let w := Sum.elim M.weight M.weight
  have hw : ∀ j, 0 < w j := by rintro (j|j) <;> exact M.positive j
  let a := Sum.elim (M.coord x) (0 : Space r)
  let b := Sum.elim (0 : Space r) (M.coord y)
  let f (t : Fin r ⊕ Fin r → ℝ) := (M.mulPoly i).eval₂ (algebraMap ℚ ℝ) t
  have hz : f 0 = 0 := by
    have hh := M.mulLaw 1 1 i
    have he : Sum.elim (M.coord 1) (M.coord 1) = (0 : Fin r ⊕ Fin r → ℝ) := by
      funext j; cases j <;> simp [h₀]
    rw [he,one_mul,h₀,Pi.zero_apply] at hh
    exact hh.symm
  have ha : f a = M.coord x i := by
    have hh := M.mulLaw x 1 i
    rw [mul_one,h₀] at hh
    exact hh.symm
  have hb : f b = M.coord y i := by
    have hh := M.mulLaw 1 y i
    rw [one_mul,h₀] at hh
    exact hh.symm
  have ha' : a+b = Sum.elim (M.coord x) (M.coord y) := by
    funext j; cases j <;> simp [a,b]
  have hh : f (a+b) + f 0 = f a + f b := by
    rcases h with h|h
    · rw [add_comm a b,add_comm (f a)]
      apply eval_split hw (M.mulDegree i)
      rintro (j|j) hj
      · exact ⟨h j hj,rfl⟩
      exact (hj rfl).elim
    apply eval_split hw (M.mulDegree i)
    rintro (j|j) hj
    · exact (hj rfl).elim
    exact ⟨h j hj,rfl⟩
  rw [ha',hz,add_zero,ha,hb] at hh
  rw [M.mulLaw]
  exact hh

theorem mul_highest (h₀ : M.coord 1 = 0) {x y : G}
    (h : M.Highest x ∨ M.Highest y) :
    M.coord (x*y) = M.coord x + M.coord y := by
  funext i
  exact M.mul_coordinate h₀ (h.imp (fun a j hj => a j hj i) (fun a j hj => a j hj i))

def axis (j : Fin r) (t : ℝ) := M.coord.symm (Pi.single j t)

theorem coord_axis (j : Fin r) (t : ℝ) : M.coord (M.axis j t) = Pi.single j t :=
  M.coord.apply_symm_apply _

variable {M} {j : Fin r}

theorem axis_highest (hj : ∀ i, M.weight i ≤ M.weight j) (t : ℝ) :
    M.Highest (M.axis j t) := by
  intro l hl
  by_cases h : l = j
  · rwa [h]
  exact (hl (by rw [coord_axis,Pi.single_eq_of_ne h])).elim

theorem axis_zero (h₀ : M.coord 1 = 0) (j : Fin r) : M.axis j 0 = 1 :=
  M.coord.injective (by rw [coord_axis,h₀,Pi.single_zero])

theorem axis_add (h₀ : M.coord 1 = 0) (hj : ∀ i, M.weight i ≤ M.weight j) (s t : ℝ) :
    M.axis j (s+t) = M.axis j s * M.axis j t := by
  apply M.coord.injective
  rw [M.mul_highest h₀ (.inl (axis_highest hj s)),coord_axis,coord_axis,coord_axis,Pi.single_add]

theorem axis_comm (h₀ : M.coord 1 = 0) (hj : ∀ i, M.weight i ≤ M.weight j)
    (s : ℝ) (x : G) : M.axis j s * x = x * M.axis j s := by
  apply M.coord.injective
  rw [M.mul_highest h₀ (.inl (axis_highest hj s)),
    M.mul_highest h₀ (.inr (axis_highest hj s)),add_comm]

end GradedGroup

variable {p : Presentation} {M : Realization p} {s D : ℕ}

def Realization.central (h : NilSize M s D) (j : Fin p.dim) (hj : ∀ i, i ≤ j) :
    CentralLine M.lattice where
  z := M.law.axis j
  zero := GradedGroup.axis_zero h.identity _
  add := GradedGroup.axis_add h.identity (fun i => h.sorted (hj i))
  central := GradedGroup.axis_comm h.identity (fun i => h.sorted (hj i))
  integral n := by
    apply (h.integral _).mpr
    intro i
    rw [GradedGroup.coord_axis,Pi.single_apply]
    exact ⟨if i = j then n else 0,by split <;> simp_all⟩

end SarnakK.Malcev
