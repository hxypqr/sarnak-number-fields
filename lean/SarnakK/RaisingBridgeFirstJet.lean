module

public import SarnakK.RaisingBridgeVelocity

/-!
# The first coefficient of a polynomial homomorphism

At the identity only the ordinary linear coefficients of the
coordinate formulas contribute. This gives a rational matrix on
the velocity coordinates without invoking analytic differentiation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}


namespace PowerPath
open Polynomial

variable {ι : Type} [Fintype ι]

theorem first_coeff (f : ℚ →+* ℝ) (P : MvPolynomial ι ℚ) (g : ι → Polynomial ℝ)
    (hg : ∀ i, (g i).eval 0 = 0) :
    (specialize f P g).coeff 1 =
      ∑ i, f (P.coeff (Finsupp.single i 1)) * (g i).coeff 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have he : specialize f (MvPolynomial.C a) g = C (f a) := by
      apply on_naturals
      intro n
      rw [eval_specialize,MvPolynomial.eval₂_C,eval_C]
    simp [he,MvPolynomial.coeff_C,eq_comm]
  | add P Q hp hq =>
    have he : specialize f (P+Q) g = specialize f P g + specialize f Q g := by
      apply on_naturals
      intro n
      rw [eval_specialize,MvPolynomial.eval₂_add,eval_add,eval_specialize,eval_specialize]
    simp [he,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X P j _ =>
    have he : specialize f (P*MvPolynomial.X j) g = specialize f P g * g j := by
      apply on_naturals
      intro n
      rw [eval_specialize,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,eval_mul,eval_specialize]
    have h0 : (specialize f P g).eval 0 = f (P.coeff 0) := by
      rw [eval_specialize,← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero,
        MvPolynomial.eval₂_comp]
      congr 1
      funext i
      simp [hg]
    rw [he,← PowerFlow.derivative_zero,derivative_mul,eval_add,eval_mul,eval_mul,
      hg,h0,mul_zero,zero_add,PowerFlow.derivative_zero]
    symm
    apply (Finset.sum_eq_single j ?_ ?_).trans
    · rw [MvPolynomial.coeff_mul_X']
      simp
    · intro i _ hij
      rw [MvPolynomial.coeff_mul_X']
      simp [hij.symm]
    simp

end PowerPath

namespace PowerFlow

variable {x : M.G} (u : PowerFlow M x)

theorem hom (h : NilSize M s D) (φ : M.G →* M.G) (w : PowerFlow M (φ x))
    (i : Fin p.dim) (Q : MvPolynomial (Fin p.dim) ℚ)
    (hQ : ∀ y, M.law.coord (φ y) i = Q.eval₂ (algebraMap ℚ ℝ) (M.law.coord y)) :
    w.velocity i = ∑ j, algebraMap ℚ ℝ (Q.coeff (Finsupp.single j 1)) * u.velocity j := by
  have he : w.P i = specialize (algebraMap ℚ ℝ) Q u.P := by
    apply on_naturals
    intro n
    rw [← w.coord,w.nat,← map_pow,hQ,eval_specialize]
    congr 1
    funext j
    rw [← u.coord,u.nat]
  rw [velocity,he,first_coeff]
  · rfl
  intro j
  rw [← u.coord,u.zero,h.identity,Pi.zero_apply]

theorem fixed_iff (h : NilSize M s D) (φ : M.G →* M.G)
    (Q : Fin p.dim → MvPolynomial (Fin p.dim) ℚ)
    (hQ : ∀ y i, M.law.coord (φ y) i = (Q i).eval₂ (algebraMap ℚ ℝ) (M.law.coord y))
    (u : PowerFlow M x) :
    φ x = x ↔ ∀ i, ∑ j, (algebraMap ℚ ℝ ((Q i).coeff (Finsupp.single j 1)) -
      if j = i then 1 else 0) * u.velocity j = 0 := by
  let w := ofPoint h (φ x)
  have he (i) : (∑ j, (algebraMap ℚ ℝ ((Q i).coeff (Finsupp.single j 1)) -
      if j = i then 1 else 0) * u.velocity j) = w.velocity i - u.velocity i := by
    simp only [sub_mul,Finset.sum_sub_distrib,← u.hom h φ w i (Q i) (fun y => hQ y i),
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [he,sub_eq_zero]
  constructor
  · intro hx i
    have hh := w.difference u h i (by rw [hx]; intros; rfl)
    exact sub_eq_zero.mp (hh.trans (by rw [hx,sub_self]))
  exact w.injective u h

end PowerFlow
end SarnakK.PrimeTransfer
