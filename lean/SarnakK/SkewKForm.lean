module

public import SarnakK.SkewKLog

/-!
# The alternating form has rational coefficients from the original product law
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

def entry (M : Realization p) (j i k : Fin p.dim) :=
  (M.law.mulPoly j).coeff
    (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr k) 1)

def pair (M : Realization p) (j : Fin p.dim) (x y : Space p.dim) : ℝ :=
  ∑ i, ∑ k, algebraMap ℚ ℝ (entry M j i k) * x i * y k

theorem entry_num (h : NilSize M s D) (j i k : Fin p.dim) :
    (entry M j i k).num.natAbs ≤ D := (h.mul j).num _

theorem entry_den (h : NilSize M s D) (j i k : Fin p.dim) :
    (entry M j i k).den ≤ D := (h.mul j).den _

theorem cross (h : NilSize M s D) (j : Fin p.dim) (x y : M.G) :
    (productPoly h j x y).coeff 2 - (productPoly h j x 1).coeff 2 -
      (productPoly h j 1 y).coeff 2 = pair M j (logarithm h x) (logarithm h y) := by
  unfold productPoly
  rw [power_one]
  exact cross_coeff _ _ _ (power_zero h x) (power_zero h y)

theorem alternate (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    jump M j x y = pair M j (logarithm h x) (logarithm h y) -
      pair M j (logarithm h y) (logarithm h x) := by
  rw [← cross h,← cross h,(product_one h j x).1,(product_one h j y).2,
    (product_one h j y).1,(product_one h j x).2,← quadratic h hj]
  ring

theorem jump_depends (h : NilSize M s D) (j : Fin p.dim) {x y a b : M.G}
    (hx : ∀ i, i < j → logarithm h x i = logarithm h a i)
    (hy : ∀ i, i < j → logarithm h y i = logarithm h b i) :
    jump M j x y = jump M j a b := by
  have hx' := ((PowerFlow.ofPoint h x).before (PowerFlow.ofPoint h a) h j).mp hx
  have hy' := ((PowerFlow.ofPoint h y).before (PowerFlow.ofPoint h b) h j).mp hy
  unfold jump
  rw [h.chain.product j hx' hy',h.chain.product j hy' hx']
  ring

def front (j : Fin p.dim) : Space p.dim →ₗ[ℝ] Space j.val where
  toFun x i := x ⟨i.val,lt_trans i.isLt j.isLt⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def pad (j : Fin p.dim) : Space j.val →ₗ[ℝ] Space p.dim where
  toFun x i := if hi : i < j then x ⟨i.val,hi⟩ else 0
  map_add' := by
    intro x y
    ext i
    by_cases hi : i < j <;> simp [hi]
  map_smul' := by
    intro a x
    ext i
    by_cases hi : i < j <;> simp [hi]

theorem front_pad (j : Fin p.dim) (x : Space j.val) : front j (pad j x) = x := by
  funext i
  exact dite_eq_left (show (⟨i.val,lt_trans i.isLt j.isLt⟩ : Fin p.dim) < j from i.isLt)

theorem pad_before (j : Fin p.dim) (x : Space p.dim) (i) (hi : i < j) :
    pad j (front j x) i = x i := by
  simp [pad,hi,front]

theorem jump_front (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    let a := pad j (front j (logarithm h x))
    let b := pad j (front j (logarithm h y))
    jump M j x y = pair M j a b - pair M j b a := by
  intro a b
  have ha : ∀ i, i < j → logarithm h x i = logarithm h ((logarithm h).symm a) i := by
    rw [Equiv.apply_symm_apply]
    exact fun i hi => (pad_before _ _ i hi).symm
  have hb : ∀ i, i < j → logarithm h y i = logarithm h ((logarithm h).symm b) i := by
    rw [Equiv.apply_symm_apply]
    exact fun i hi => (pad_before _ _ i hi).symm
  rw [jump_depends h j ha hb,alternate h hj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
