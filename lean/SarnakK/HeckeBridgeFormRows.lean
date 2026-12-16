module

public import SarnakK.HeckeBridgeFormFields

/-!
# The additive layer of independent homogeneous coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {D : ℕ → Type}

def Rows (e : Coordinates K) (s : ℕ) (D : ℕ → Type) :
    Submodule ℝ (∀ j, 𝓞 K → D j → ℝ) where
  carrier := {x | (∀ j a, Form e j (fun t => x j t a)) ∧ ∀ j, s < j → x j = 0}
  zero_mem' := ⟨fun j _ => Form.zero e j,fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun j a => (hx.1 j a).plus (hy.1 j a),?_⟩
    intro j hj
    rw [Pi.add_apply,hx.2 j hj,hy.2 j hj,add_zero]
  smul_mem' := by
    intro c x hx
    refine ⟨fun j a => (hx.1 j a).smul c,?_⟩
    intro j hj
    rw [Pi.smul_apply,hx.2 j hj,smul_zero]

namespace Rows
variable (x : Rows e s D)

theorem form (j : ℕ) (a : D j) : Form e j (fun t => x.val j t a) := x.property.1 _ _

theorem vanish (j : ℕ) (h : s < j) : x.val j = 0 := x.property.2 _ h

def jet (e : Coordinates K) (s : ℕ) (D : ℕ → Type) [∀ j, Fintype (D j)] :
    Jet e s (Rows e s D) where
  I := D
  coeff j a := {
    toFun x t := x.val j t a
    map_zero' := rfl
    map_add' _ _ := rfl }
  form j a x := form x j a
  degree j hj a x := funext fun t => by
    change x.val j t a = 0
    rw [vanish x j hj]
    rfl
  unique x h := Subtype.ext (funext fun j => funext fun t => funext fun a => congrFun (h j a) t)
  lift j hj f hf := by
    let g (t : 𝓞 K) (a : D j) := f a t
    let y : ∀ j, 𝓞 K → D j → ℝ := Pi.single j g
    have h (l) (hl : j ≠ l) : y l = 0 := Pi.single_eq_of_ne hl.symm _
    have h' : y j = g := Pi.single_eq_same _ _
    have hy : y ∈ Rows e s D := by
      refine ⟨?_,fun l hl => h l (by omega)⟩
      intro l a
      by_cases hl : j = l
      · subst l
        rw [h']
        exact hf _
      rw [h _ hl]
      exact Form.zero e _
    refine ⟨⟨y,hy⟩,?_,?_⟩
    · intro a
      funext t
      exact congrArg (fun F => F t a) h'
    intro l hl a
    funext t
    exact congrArg (fun F => F t a) (h _ hl)

end Rows
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
