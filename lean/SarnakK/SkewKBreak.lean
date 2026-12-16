module

public import SarnakK.RealizeKPairQuotient
public import SarnakK.RaisingBridgeFirstJet

/-!
# The first coordinate where multiplication fails to commute

The multiplication law is triangular. Before the first failure the two
orders of a product agree. At that coordinate the difference of the two
orders is biadditive and the accumulated error in a power is quadratic.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

def Before (M : Realization p) (j : Fin p.dim) (x y : M.G) : Prop :=
  ∀ i, i < j → M.law.coord x i = M.law.coord y i

def Stable (M : Realization p) (j : Fin p.dim) : Prop :=
  ∀ x y, Before M j (x*y) (y*x)

def jump (M : Realization p) (j : Fin p.dim) (x y : M.G) :=
  M.law.coord (x*y) j - M.law.coord (y*x) j

theorem first (hn : ¬ (∀ x y : M.G, Commute x y)) :
    ∃ j, Stable M j ∧ ∃ x y, jump M j x y ≠ 0 := by
  let T := Finset.univ.filter fun j => ∃ x y, jump M j x y ≠ 0
  have ht : T.Nonempty := by
    by_contra hh
    apply hn
    intro x y
    apply M.law.coord.injective
    funext j
    apply sub_eq_zero.mp
    by_contra h
    exact hh ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,h⟩⟩
  refine ⟨T.min' ht,?_,(Finset.mem_filter.mp (T.min'_mem ht)).2⟩
  intro x y i hi
  apply sub_eq_zero.mp
  by_contra h
  exact hi.not_ge (T.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,h⟩))

theorem Before.trans {x y z : M.G} (hx : Before M j x y) (hy : Before M j y z) :
    Before M j x z := fun i hi => (hx _ hi).trans (hy _ hi)

theorem Before.mul (h : NilSize M s D) {x y a b : M.G}
    (hx : Before M j x a) (hy : Before M j y b) :
    Before M j (x*y) (a*b) := by
  intro i hi
  rw [h.chain.product i (fun k hk => hx k (hk.trans hi)) (fun k hk => hy k (hk.trans hi)),
    hx i hi,hy i hi,sub_self,sub_self,add_zero,add_zero]

theorem jump_swap (x y : M.G) : jump M j y x = -jump M j x y := by
  unfold jump
  ring

theorem jump_mul (h : NilSize M s D) (hj : Stable M j) (x y z : M.G) :
    jump M j (x*y) z = jump M j x z + jump M j y z := by
  have h₁ := h.chain.product j (x:=x) (a:=x) (fun _ _ => rfl) (hj y z)
  have h₂ := h.chain.product j (y:=y) (b:=y) (hj x z) (fun _ _ => rfl)
  unfold jump
  simp only [mul_assoc] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem jump_pow (h : NilSize M s D) (hj : Stable M j) (x y : M.G) (n : ℕ) :
    jump M j (x^n) y = n * jump M j x y := by
  induction n with
  | zero => simp [jump]
  | succ n ih =>
    rw [pow_succ,jump_mul h hj,ih,Nat.cast_succ]
    ring

theorem jump_square (h : NilSize M s D) (hj : Stable M j) (x y : M.G) (n : ℕ) :
    jump M j (x^n) (y^n) = (n:ℝ)^2 * jump M j x y := by
  rw [jump_pow h hj,jump_swap,jump_pow h hj,jump_swap (M:=M) (j:=j) x y]
  ring

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
