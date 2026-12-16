module

public import Mathlib

/-!
# Polynomial growth of the coordinate modulus

For an arbitrary real multivariate polynomial, the value and the
Lipschitz constant on each ball of radius R ≥ 1 have a common
polynomial majorant in R. The estimates are uniform in the inputs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem polynomial_modulus (p : MvPolynomial I ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ {R : ℝ}, 1 ≤ R →
    ∀ x y : I → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖eval x p‖ ≤ C*R^d ∧ ‖eval x p - eval y p‖ ≤ C*R^d * ‖x-y‖ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖,norm_nonneg _,0,?_⟩
    intro R hR x y _ _
    simp only [eval_C,pow_zero,mul_one,sub_self,norm_zero]
    exact ⟨le_rfl,by positivity⟩
  | add p q hp hq =>
    obtain ⟨A,hA,d,hd⟩ := hp
    obtain ⟨B,hB,e,he⟩ := hq
    refine ⟨A+B,by positivity,d+e,?_⟩
    intro R hR x y hx hy
    obtain ⟨ha,ha'⟩ := hd hR x y hx hy
    obtain ⟨hb,hb'⟩ := he hR x y hx hy
    have hh : A*R^d+B*R^e ≤ (A+B)*R^(d+e) := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right d e)) hA)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_left e d)) hB)
    rw [map_add,map_add,add_sub_add_comm]
    refine ⟨(norm_add_le _ _).trans ((add_le_add ha hb).trans hh),?_⟩
    refine (norm_add_le _ _).trans ((add_le_add ha' hb').trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  | mul_X p i hp =>
    obtain ⟨A,hA,d,hd⟩ := hp
    refine ⟨2*A,by positivity,d+1,?_⟩
    intro R hR x y hx hy
    have h₀ : 0 ≤ R := zero_le_one.trans hR
    obtain ⟨ha,ha'⟩ := hd hR x y hx hy
    have hx' := (norm_le_pi_norm x i).trans hx
    have hy' := (norm_le_pi_norm y i).trans hy
    have he : ‖x i-y i‖ ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
    have hpow : A*R^d ≤ A*R^(d+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) hA
    rw [map_mul,map_mul,eval_X,eval_X,show eval x p*x i - eval y p*y i =
      eval x p*(x i-y i) + (eval x p-eval y p)*y i by ring]
    constructor
    · rw [norm_mul]
      refine (mul_le_mul ha hx' (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_succ]
      nlinarith [show 0 ≤ A*R^d*R by positivity]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (ha.trans hpow) he (norm_nonneg _) (by positivity))
      (mul_le_mul ha' hy' (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring

def coords (p : J → MvPolynomial I ℝ) (x : I → ℝ) : J → ℝ := fun j => eval x (p j)

theorem coords_modulus (p : J → MvPolynomial I ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ {R : ℝ}, 1 ≤ R →
    ∀ x y : I → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖coords p x - coords p y‖ ≤ C*R^d*‖x-y‖ := by
  choose A hA e he using fun j => polynomial_modulus (p j)
  refine ⟨∑ j, A j,Finset.sum_nonneg fun j _ => hA j,∑ j, e j,?_⟩
  intro R hR x y hx hy
  have h₀ := zero_le_one.trans hR
  have hpos : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ => hA j
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hc : A j ≤ ∑ k, A k := Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ j)
  have hd : e j ≤ ∑ k, e k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (e k)) (Finset.mem_univ j)
  exact (he j hR x y hx hy).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_right₀ hR hd) (by positivity) hpos) (norm_nonneg _))

end SarnakK.Malcev
