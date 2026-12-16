module

public import SarnakK.CharBridgePlaneSlice
public import SarnakK.HeckeBridgeLinearPlanes

/-! # Vanishing of the two earlier groups of coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℕ} {v : J → ℕ} {m l : ℕ} {A : Matrix I J ℚ}

namespace Slice
variable (L : Slice w v A m l)

omit [Fintype J] in
theorem expand_left (A : Matrix I J ℚ) (x : I → ℝ) :
    x = ∑ i, x i • column A (.inl i) := by
  funext i
  simp [column,Finset.sum_apply,Pi.single_apply]

omit [Fintype I] in
theorem expand_right (A : Matrix I J ℚ) (x : J → ℝ) :
    evaluateMatrix A x = ∑ i, x i • column A (.inr i) := by
  funext i
  simp only [evaluateMatrix,Finset.sum_apply,column,Sum.elim_inr,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype I] [Fintype J] in
theorem mark_late (a : L.Axis) : (L.mark a).val ∉ pool w v (m+1) l := by
  change ¬m+1 ≤ w a.val
  rw [a.property.2.1]
  omega

omit [Fintype J] in
theorem high (x : I → ℝ) (hx : ∀ i, w i ≤ m → x i = 0) : L.read x = 0 := by
  funext a
  change L.basis.coord (L.mark a) x = 0
  rw [expand_left A x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases le_or_gt (w i) m with hi|hi
  · simp [hx i hi]
  rw [map_smul,L.first (L.mark a) (L.mark_late a) (.inl i) hi,smul_zero]

omit [Fintype I] in
theorem target (x : J → ℝ) (hx : ∀ i, v i < l → x i = 0) :
    L.read (evaluateMatrix A x) = 0 := by
  funext a
  change L.basis.coord (L.mark a) _ = 0
  rw [expand_right A x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge (v i) l with hi|hi
  · simp [hx i hi]
  rw [map_smul,L.first (L.mark a) (L.mark_late a) (.inr i) hi,smul_zero]

def coord (u : I ⊕ J) : (I → ℝ) →ₗ[ℝ] ℝ :=
  if h : u ∈ L.indices then L.basis.coord ⟨u,h⟩ else 0

def solve : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi fun r => L.coord (.inr r)

omit [Fintype I] [Fintype J] in
theorem solve_low (x : I → ℝ) (a : J) (h : v a < l) : L.solve x a = 0 := by
  have hn : Sum.inr a ∉ L.indices := fun ha => h.not_ge (L.sub ha)
  simp [solve,coord,hn]

omit [Fintype J] in
theorem coord_vanish (hl : l ≤ m) (x : I → ℝ)
    (hx : ∀ i, w i < m → x i = 0) (hr : L.read x = 0) (i : I) (hi : w i ≤ m) :
    L.coord (.inl i) x = 0 := by
  unfold coord
  split
  next h =>
    rcases hi.eq_or_lt with hw|hw
    · exact congrFun hr (⟨i,hl,hw,h⟩ : L.Axis)
    have hs : Sum.inl i ∉ pool w v m l := hw.not_ge
    rw [expand_left A x,map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases lt_or_ge (w r) m with h'|h'
    · simp [hx r h']
    rw [map_smul,L.second ⟨_,h⟩ hs (.inl r) h',smul_zero]
  rfl

end Slice

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport