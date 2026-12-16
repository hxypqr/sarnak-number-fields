module

public import SarnakK.HeckeBridgePowerGrid

/-!
# The first coefficient of a polynomial applied to paths through the origin
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace PowerGrid
open Malcev Polynomial
variable {d j k l s : ℕ} {f g : ℕ → ℝ}

variable {I : Type} [Fintype I]

theorem coeff_product (P Q : Polynomial ℝ) :
    (P*Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by
    ext ⟨a,b⟩
    simp
    omega
  rw [h]
  simp

open MvPolynomial in
theorem first_coefficient (p : MvPolynomial I ℚ) (v : I → Polynomial ℝ)
    (hz : ∀ i, (v i).coeff 0 = 0) :
    ∃ Q : Polynomial ℝ, (∀ t, Q.eval t =
      p.eval₂ (algebraMap ℚ ℝ) (fun i => (v i).eval t)) ∧
      Q.coeff 0 = (p.coeff 0:ℝ) ∧
      Q.coeff 1 = ∑ i, ((p.coeff (Finsupp.single i 1)):ℝ)*(v i).coeff 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C (a:ℝ),fun t => by simp,by simp,?_⟩
    have h (i : I) : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro he
      have hf := DFunLike.congr_fun he i
      simp at hf
    simp [MvPolynomial.coeff_C,h]
  | add p q hp hq =>
    obtain ⟨P,hP,h₀,h₁⟩ := hp
    obtain ⟨Q,hQ,h₀',h₁'⟩ := hq
    refine ⟨P+Q,fun t => ?_,?_,?_⟩
    · rw [Polynomial.eval_add,hP,hQ,MvPolynomial.eval₂_add]
    · rw [Polynomial.coeff_add,h₀,h₀',AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Rat.cast_add]
    simp only [Polynomial.coeff_add,h₁,h₁',AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Rat.cast_add,
      add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨P,hP,h₀,_⟩ := hp
    refine ⟨P * v i,fun t => ?_,?_,?_⟩
    · rw [Polynomial.eval_mul,hP,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    · rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,← Polynomial.coeff_zero_eq_eval_zero (v i),hz,mul_zero,coeff_mul_X']
      simp
    rw [coeff_product,h₀,hz,mul_zero,add_zero,Finset.sum_eq_single i]
    · rw [coeff_mul_X']
      simp
    · intro j _ hji
      rw [coeff_mul_X']
      simp [hji.symm]
    intro hi
    exact (hi (Finset.mem_univ _)).elim

end PowerGrid
end Lifting
end SarnakK.PrimeTransfer.MarkWave
