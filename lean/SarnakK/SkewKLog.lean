module

public import SarnakK.SkewKPowers
public import SarnakK.DetectKCross

/-!
# The class-two product formula from polynomial coefficients
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

open Polynomial

theorem power_zero (h : NilSize M s D) (x : M.G) (i : Fin p.dim) :
    ((PowerFlow.ofPoint h x).P i).eval 0 = 0 := by
  rw [← PowerFlow.coord,PowerFlow.zero,h.identity,Pi.zero_apply]

theorem power_one (h : NilSize M s D) :
    (PowerFlow.ofPoint h 1).P = fun _ => 0 := by
  funext i
  apply on_naturals
  intro n
  rw [← PowerFlow.coord,PowerFlow.nat,one_pow,h.identity,Pi.zero_apply,eval_zero]

theorem product_one (h : NilSize M s D) (j : Fin p.dim) (x : M.G) :
    productPoly h j x 1 = (PowerFlow.ofPoint h x).P j ∧
    productPoly h j 1 x = (PowerFlow.ofPoint h x).P j := by
  constructor <;> apply on_naturals <;> intro n <;>
    simp [product_eval,← PowerFlow.coord,PowerFlow.nat]

theorem product_linear (h : NilSize M s D) (j : Fin p.dim) (x y : M.G) :
    (productPoly h j x y).coeff 1 = logarithm h x j + logarithm h y j := by
  have hn (x y : M.G) (i : Fin p.dim ⊕ Fin p.dim) :
      ((Sum.elim (PowerFlow.ofPoint h x).P (PowerFlow.ofPoint h y).P) i).eval 0 = 0 := by
    rcases i with i|i
    · exact power_zero h x i
    · exact power_zero h y i
  change _ = ((PowerFlow.ofPoint h x).P j).coeff 1 + ((PowerFlow.ofPoint h y).P j).coeff 1
  rw [← (product_one h j x).1,← (product_one h j y).2]
  unfold productPoly
  rw [first_coeff _ _ _ (hn x y),first_coeff _ _ _ (hn x 1),first_coeff _ _ _ (hn 1 y)]
  simp only [power_one, Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,coeff_zero,
    mul_zero,Finset.sum_const_zero,zero_add,add_zero]

theorem product_log (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    logarithm h (x*y) j = logarithm h x j + logarithm h y j + jump M j x y / 2 := by
  change ((PowerFlow.ofPoint h (x*y)).P j).coeff 1 = _
  rw [power_polynomial h hj,coeff_sub,product_linear,coeff_mul_C,coeff_sub]
  norm_num [coeff_X_pow]
  <;> ring

theorem prefix_log (h : NilSize M s D) (hj : Stable M j) (x y : M.G) (i : Fin p.dim)
    (hi : i < j) : logarithm h (x*y) i = logarithm h x i + logarithm h y i := by
  have ht : Stable M i := fun a b k hk => hj a b k (hk.trans hi)
  rw [product_log h ht,jump,hj x y i hi]
  ring

theorem quadratic (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    (productPoly h j x y).coeff 2 - (productPoly h j y x).coeff 2 = jump M j x y := by
  have he : productPoly h j x y - productPoly h j y x = X^2 * C (jump M j x y) := by
    apply on_naturals
    intro n
    rw [eval_sub,product_eval,product_eval,eval_mul,eval_pow,eval_X,eval_C]
    exact jump_square h hj x y n
  rw [← coeff_sub,he,coeff_mul_C,coeff_X_pow]
  simp

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
