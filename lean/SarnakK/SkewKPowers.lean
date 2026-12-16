module

public import SarnakK.SkewKBreak

/-!
# The triangular correction in the product of powers
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

theorem before_refl (j : Fin p.dim) (x : M.G) : Before M j x x := fun _ _ => rfl

theorem power_product (h : NilSize M s D) (hj : Stable M j) (x y : M.G) (n : ℕ) :
    Before M j ((x*y)^n) (x^n*y^n) ∧
      M.law.coord ((x*y)^n) j = M.law.coord (x^n*y^n) j -
        (((n:ℝ)^2-n)/2)*jump M j x y := by
  induction n with
  | zero => simp [before_refl]
  | succ n ih =>
    have hy : Before M j (y^n*x) (x*y^n) := hj _ _
    have hm := Before.mul h (before_refl (M:=M) j (x^n)) hy
    have h₁ := Before.mul h ih.1 (before_refl (M:=M) j (x*y))
    have h₂ := Before.mul h hm (before_refl (M:=M) j y)
    have eq₁ := h.chain.product j ih.1 (before_refl (M:=M) j (x*y))
    have eq₂ := h.chain.product j hm (before_refl (M:=M) j y)
    have eq₃ := h.chain.product j (before_refl (M:=M) j (x^n)) hy
    have eq₄ := jump_pow h hj y x n
    rw [jump_swap (M:=M) (j:=j) x y] at eq₄
    unfold jump at eq₄ ⊢
    simp only [pow_succ,mul_assoc,Nat.cast_succ] at h₁ h₂ eq₁ eq₂ eq₃ ⊢
    refine ⟨h₁.trans h₂,?_⟩
    obtain ⟨_,eq₀⟩ := ih
    unfold jump at eq₀
    linear_combination eq₀ + eq₁ + eq₂ + eq₃ + eq₄

open Polynomial

def productPoly (h : NilSize M s D) (j : Fin p.dim) (x y : M.G) : Polynomial ℝ :=
  specialize (algebraMap ℚ ℝ) (M.law.mulPoly j)
    (Sum.elim (PowerFlow.ofPoint h x).P (PowerFlow.ofPoint h y).P)

theorem product_eval (h : NilSize M s D) (j : Fin p.dim) (x y : M.G) (n : ℕ) :
    (productPoly h j x y).eval (n:ℝ) = M.law.coord (x^n*y^n) j := by
  rw [productPoly,eval_specialize,M.law.mulLaw]
  congr 1
  funext i
  rcases i with i|i
  · simp only [Sum.elim_inl,← PowerFlow.coord,PowerFlow.nat]
  · simp only [Sum.elim_inr,← PowerFlow.coord,PowerFlow.nat]

theorem power_polynomial (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    (PowerFlow.ofPoint h (x*y)).P j = productPoly h j x y -
      (X^2-X)*C (jump M j x y / 2) := by
  apply on_naturals
  intro n
  rw [← PowerFlow.coord,PowerFlow.nat,eval_sub,product_eval,eval_mul,eval_sub,eval_pow,
    eval_X,eval_C,(power_product h hj x y n).2]
  ring

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
