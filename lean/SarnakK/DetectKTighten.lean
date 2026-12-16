module

public import SarnakK.DetectKScheme

/-! # Extending a character on the second layer and reducing the nonlinear filtration -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators


open Subgroup
open scoped commutatorElement

variable {G Y : Type} [Group G] [Group Y] {i j k n m : ℕ}

open Polynomial Interpolation
variable {I : Type} [Fintype I]

namespace Scheme
variable {C : Model G I} (S : Scheme C) {x y : G} {f : ℕ → G} {u v : I → ℝ}

variable {a : I → ℤ}


structure Compatible (S : Scheme C) (a : I → ℤ) : Prop where
  add : ∀ x ∈ S.F.H 2, ∀ y ∈ S.F.H 2, C.char a (x*y) = C.char a x + C.char a y
  kill : ∀ x ∈ S.F.H 1, ∀ y ∈ S.F.H 1, C.char a ⁅x,y⁆ = 0

variable {S}

def Compatible.tighten (h : S.Compatible a) : Layers G where
  H i := {
    carrier := {x | x ∈ S.F.H i ∧ (2 ≤ i → C.char a x = 0)}
    one_mem' := ⟨(S.F.H i).one_mem,fun _ => by rw [Model.char,C.one,map_zero]⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      refine ⟨(S.F.H i).mul_mem hx hy,fun hi => ?_⟩
      rw [h.add x (S.F.down hi hx) y (S.F.down hi hy),hx' hi,hy' hi,zero_add]
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      refine ⟨(S.F.H i).inv_mem hx,fun hi => ?_⟩
      rw [Model.char,C.log_inv,map_neg]
      exact neg_eq_zero.mpr (hx' hi) }
  down := by
    rintro i j hij x ⟨hx,hx'⟩
    exact ⟨S.F.down hij hx,fun hi => hx' (hi.trans hij)⟩
  comm := by
    rintro i j x y ⟨hx,_⟩ ⟨hy,_⟩
    exact ⟨S.F.comm hx hy,fun _ => h.kill x (S.start hx) y (S.start hy)⟩

def Compatible.cut (h : S.Compatible a) : Scheme C where
  F := h.tighten
  V i := if 2 ≤ i then S.V i ⊓ LinearMap.ker (form a) else S.V i
  same := by
    ext x
    change (x ∈ S.F.H 0 ∧ (2 ≤ 0 → _)) ↔ x ∈ S.F.H 1 ∧ (2 ≤ 1 → _)
    simp [S.same]
  mem := by
    intro i x
    change (x ∈ S.F.H i ∧ (2 ≤ i → C.char a x = 0)) ↔ _
    by_cases hi : 2 ≤ i <;> simp [hi,S.mem,Model.char]

theorem Compatible.additive (h : S.Compatible a) : S.F.Additive (C.char a) := by
  intro x hx y hy
  have hh {z : G} (hz : z ∈ S.F.H 0) : z ∈ h.cut.F.H 1 :=
    ⟨S.start hz,by omega⟩
  exact h.cut.log_add (hh hx) (hh hy) (by
    change S.V 2 ⊓ LinearMap.ker (form a) ≤ LinearMap.ker (form a)
    exact inf_le_right)

theorem Compatible.mem_poly (h : S.Compatible a) (hf : f ∈ S.F.poly.H 0)
    {b c : ℝ} (he : ∀ n : ℕ, C.char a (f n) = b+n*c) : f ∈ h.cut.F.poly.H 0 := by
  have hs := Layers.mem_refine h.additive hf he
  exact Layers.criterion.mpr (fun k n => Layers.criterion.mp hs k n)

end Scheme
end SarnakK.PrimeTransfer.MarkWave.OneParameter
