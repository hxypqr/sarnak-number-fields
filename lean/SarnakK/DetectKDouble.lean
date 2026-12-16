module

public import SarnakK.DetectKModelLog

/-! # Product charts and logarithmic rows -/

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


namespace Model

variable {C : Model G I} {x y : G} {f g : ℕ → G} {u v : I → ℝ}


def pairLog (C : Model G I) : (G × G) ≃ (I ⊕ I → ℝ) where
  toFun p := Sum.elim (C.log p.1) (C.log p.2)
  invFun v := (C.log.symm (v ∘ Sum.inl),C.log.symm (v ∘ Sum.inr))
  left_inv := by
    intro p
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply]
  right_inv := by
    intro v
    funext i
    cases i <;> simp

def double (C : Model G I) : Model (G × G) (I ⊕ I) where
  log := C.pairLog
  one := by
    funext i
    cases i <;> simp [pairLog,C.one]
  plus := by
    intro v a b
    exact Prod.ext (C.plus (v ∘ Sum.inl) a b) (C.plus (v ∘ Sum.inr) a b)
  trace f u := C.trace (Prod.fst ∘ f) (u ∘ Sum.inl) ∧ C.trace (Prod.snd ∘ f) (u ∘ Sum.inr)
  powers := by
    intro x
    have hf (n : ℕ) : (x^n).1 = x.1^n := map_pow (MonoidHom.fst G G) x n
    have hg (n : ℕ) : (x^n).2 = x.2^n := map_pow (MonoidHom.snd G G) x n
    simpa only [Function.comp_def,hf,hg,pairLog,Equiv.coe_fn_mk,
      Sum.elim_inl,Sum.elim_inr] using And.intro (C.powers x.1) (C.powers x.2)
  mul := fun h h' => ⟨C.mul h.1 h'.1,C.mul h.2 h'.2⟩
  inv := fun h => ⟨C.inv h.1,C.inv h.2⟩
  read := by
    intro f u h i
    cases i with
    | inl i => exact C.read h.1 i
    | inr i => exact C.read h.2 i

omit [Fintype I] in
theorem double_log (C : Model G I) (p : G × G) :
    C.double.log p = Sum.elim (C.log p.1) (C.log p.2) := rfl

omit [Fintype I] in
theorem double_exp (C : Model G I) (v : I ⊕ I → ℝ) :
    C.double.log.symm v = (C.log.symm (v ∘ Sum.inl), C.log.symm (v ∘ Sum.inr)) := rfl

def char (C : Model G I) (w : I → ℤ) (x : G) := form w (C.log x)

theorem char_pair (C : Model G I) (w : I ⊕ I → ℤ) (x y : G) :
    C.double.char w (x,y) = C.char (w ∘ Sum.inl) x+C.char (w ∘ Sum.inr) y := by
  change (∑ i, (w i:ℝ)*C.double.log (x,y) i) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem char_diag (C : Model G I) (w : I ⊕ I → ℤ) :
    Layers.Box.diagonal (C.double.char w) = C.char (fun i => w (.inl i)+w (.inr i)) := by
  funext x
  rw [Layers.Box.diagonal,C.char_pair]
  change (∑ i, (w (.inl i):ℝ) * C.log x i) + (∑ i, (w (.inr i):ℝ) * C.log x i) =
    ∑ i, ((w (.inl i)+w (.inr i):ℤ):ℝ)*C.log x i
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem char_vert (C : Model G I) (w : I ⊕ I → ℤ) :
    Layers.Box.vertical (C.double.char w) = C.char (w ∘ Sum.inl) := by
  funext x
  rw [Layers.Box.vertical,C.char_pair,char,char,C.one,map_zero,add_zero]

end Model
end SarnakK.PrimeTransfer.MarkWave.OneParameter
