module

public import SarnakK.CharBridgePlaneKernel

/-! # A linear solver for the vanishing relative coordinates -/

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

theorem reconstruct (x : I → ℝ) :
    ∑ u, L.coord u x • column A u = x := by
  have he : ∑ i : L.indices, (L.basis.equivFun x i) • L.basis i =
      ∑ u, L.coord u x • column A u := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro u hu
      have hh : u ∉ L.indices := fun h => hu ⟨⟨u,h⟩,rfl⟩
      simp [coord,hh]
    intro i
    rw [L.value,coord,dite_eq_left i.property]
    rfl
  rw [← he,← Basis.equivFun_symm_apply,LinearEquiv.symm_apply_apply]

theorem solve_eq (hl : l ≤ m) (x : I → ℝ)
    (hx : ∀ i, w i < m → x i = 0) (hr : L.read x = 0) (i : I) (hi : w i ≤ m) :
    evaluateMatrix A (L.solve x) i = x i := by
  have h := L.reconstruct x
  rw [Fintype.sum_sum_type] at h
  let y := fun i : I => L.coord (.inl i) x
  have h' : y + evaluateMatrix A (L.solve x) = x := by
    rw [expand_left A y,expand_right A (L.solve x)]
    exact h
  have h₀ := congrFun h' i
  rw [Pi.add_apply,show y i = 0 from L.coord_vanish hl x hx hr i hi,zero_add] at h₀
  exact h₀

omit [Fintype I] [Fintype J] in
theorem support (x : L.Axis → ℝ) (i : I) (hi : w i ≠ m) : L.write x i = 0 := by
  rw [write_apply,dite_eq_right (show ¬ L.Free i from fun h => hi h.2.1)]

omit [Fintype I] [Fintype J] in
theorem tail (hl : m < l) (x : L.Axis → ℝ) : L.write x = 0 := by
  funext i
  rw [write_apply,dite_eq_right (show ¬ L.Free i from fun h => hl.not_ge h.1)]
  rfl

end Slice

variable (L : ∀ l, Slice w v A m l)

def frame : SplitFrame I (fun l => (L l).Axis) where
  read l := (L l).read
  write l := (L l).write
  right l := (L l).right

theorem quotient : QuotientFrame w v A m (frame L) where
  high l := (L l).high
  target l := (L l).target
  support l := (L l).support
  tail l := (L l).tail
  solve l hl := ⟨(L l).solve,(L l).solve_low,(L l).solve_eq hl⟩

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport