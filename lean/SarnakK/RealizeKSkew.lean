module

public import SarnakK.RealizeKLocal

/-!
# The skew part of a locally additive family of characters
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {φ : G → AddChar G ℂ} {U : Set G}
  {x y z : G}

/-- The alternating bicharacter measuring the symmetry defect. -/
def skew (φ : G → AddChar G ℂ) (x y : G) : ℂ := φ x y * conj (φ y x)

theorem skew_norm [Fintype G] (φ : G → AddChar G ℂ) (x y : G) :
    ‖skew φ x y‖ = 1 := by
  rw [skew,norm_mul,Complex.norm_conj,AddChar.norm_apply,AddChar.norm_apply,mul_one]

theorem skew_swap (φ : G → AddChar G ℂ) (x y : G) :
    skew φ x y = conj (skew φ y x) := by
  rw [skew,skew,map_mul,starRingEnd_self_apply,mul_comm]

theorem LocallyAdditive.skew_add (h : LocallyAdditive φ U) (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x+y ∈ U) (z : G) :
    skew φ (x+y) z = skew φ x z * skew φ y z := by
  rw [skew,h x hx y hy hxy,AddChar.add_apply,AddChar.map_add_eq_mul,map_mul,skew,skew]
  ring

theorem LocallyAdditive.skew_add_right (h : LocallyAdditive φ U) (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x+y ∈ U) (z : G) :
    skew φ z (x+y) = skew φ z x * skew φ z y := by
  rw [skew_swap _ z,h.skew_add hx hy hxy,map_mul,← skew_swap,← skew_swap]

theorem LocallyAdditive.sub (h : LocallyAdditive φ U) (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x-y ∈ U) : φ (x-y) = φ x - φ y := by
  rw [eq_sub_iff_add_eq,← h _ hxy _ hy (by rwa [sub_add_cancel]),sub_add_cancel]

variable [Fintype G]

theorem LocallyAdditive.skew_sub (h : LocallyAdditive φ U) (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x-y ∈ U) (z : G) :
    skew φ (x-y) z = skew φ x z * conj (skew φ y z) := by
  rw [skew,h.sub hx hy hxy,AddChar.sub_apply,AddChar.map_neg_eq_conj,
    sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul,
    skew,skew,map_mul]
  ring

theorem LocallyAdditive.skew_sub_right (h : LocallyAdditive φ U) (hx : x ∈ U)
    (hy : y ∈ U) (hxy : x-y ∈ U) (z : G) :
    skew φ z (x-y) = skew φ z x * conj (skew φ z y) := by
  rw [skew_swap _ z,h.skew_sub hx hy hxy,map_mul,← skew_swap,← skew_swap]

end SarnakK.Hecke.CoordinateInverse.Derivative
