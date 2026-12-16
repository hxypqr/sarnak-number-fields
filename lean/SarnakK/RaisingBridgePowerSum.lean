module

public import SarnakK.RaisingBridgeChainWeight
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial coordinates of powers in a triangular group

Gregory–Newton summation applied to successive coordinate increments
produces a polynomial on the nonnegative integer powers. The step
identity extends to all real parameters, and therefore to all integers.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ChainLaw
open Polynomial Malcev PowerPath
open scoped Classical

def choosePoly (d : ℕ) : Polynomial ℝ :=
  C ((d.factorial:ℝ)⁻¹) * descPochhammer ℝ d

theorem choosePoly_eval (d n : ℕ) : (choosePoly d).eval (n:ℝ) = n.choose d := by
  rw [choosePoly,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem antidifference (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, ∀ n : ℕ, q.eval (n:ℝ) = ∑ i ∈ Finset.range n, p.eval (i:ℝ) := by
  let a (k : ℕ) := (fwdDiff (1:ℝ))^[k] p.eval 0
  refine ⟨∑ k ∈ Finset.range (p.natDegree+1), choosePoly (k+1) * C (a k),?_⟩
  intro n
  simp only [eval_finsetSum,eval_mul,eval_C,choosePoly_eval]
  let u (k : ℕ) := (n.choose (k+1):ℝ) * a k
  have hsum : (∑ i ∈ Finset.range n, p.eval (i:ℝ)) = ∑ k ∈ Finset.range n, u k := by
    simpa [nsmul_eq_mul,u,a] using sum_range_shift_eq_sum_fwdDiff_iter (1:ℝ) p.eval 0 n
  rw [hsum]
  rcases le_total (p.natDegree+1) n with h|h
  · refine Finset.sum_subset (Finset.range_mono h) ?_
    intro k _ hk
    have hl := not_lt.mp (mt Finset.mem_range.mpr hk)
    have ha : a k = 0 := by
      unfold a
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (show p.natDegree < k from hl)]
      rfl
    rw [ha,mul_zero]
  symm
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro k _ hk
  have hl := not_lt.mp (mt Finset.mem_range.mpr hk)
  simp [u,Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

variable {G : Type} [Group G] {r : ℕ} {Y : G ≃ Space r}
    (h : ChainLaw Y)
    (P : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℚ)
    (hp : ∀ x y i, Y (x*y) i = (P i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (Y x) (Y y)))

include h hp in
theorem power_coordinate (x : G) (i : Fin r) :
    ∃ p : Polynomial ℝ, ∀ n : ℕ, Y (x^n) i = p.eval (n:ℝ) := by
  suffices ht : ∀ k, ∀ i : Fin r, i.val = k →
      ∃ p : Polynomial ℝ, ∀ n : ℕ, Y (x^n) i = p.eval (n:ℝ) from ht _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi
    subst k
    have hh (j : Fin r) : ∃ p : Polynomial ℝ, ∀ n : ℕ,
        (if j < i then Y (x^n) j else 0) = p.eval (n:ℝ) := by
      by_cases hj : j < i
      · simpa only [hj,ite_true] using ih _ hj j rfl
      exact ⟨0,fun n => by simp [hj]⟩
    choose q hq using hh
    let z (n : ℕ) := Y.symm (fun j => if j < i then Y (x^n) j else 0)
    let F := specialize (algebraMap ℚ ℝ) (P i) (Sum.elim q (C ∘ Y x))
    have hf (n : ℕ) : F.eval (n:ℝ) = Y (z n*x) i := by
      rw [hp]
      unfold F z
      rw [eval_specialize,Equiv.apply_symm_apply]
      congr 1
      funext j
      cases j <;> simp [hq]
    obtain ⟨u,hu⟩ := antidifference F
    refine ⟨u,?_⟩
    intro n
    rw [hu]
    induction n with
    | zero => simp [h.zero]
    | succ n ih' =>
      have hz : Y (z n) i = 0 := by simp [z]
      have he : ∀ j, j < i → Y (x^n) j = Y (z n) j := by
        intro j hj
        simp [z,hj]
      rw [pow_succ,h.product (x := x^n) (y := x) (b := x) i he (fun _ _ => rfl),
        Finset.sum_range_succ,← ih',hf,hz]
      ring

include h hp in
theorem powers (x : G) :
    ∃ g : Fin r → Polynomial ℝ, ∀ n : ℤ, ∀ i, Y (x^n) i = (g i).eval (n:ℝ) := by
  choose g hg using h.power_coordinate P hp x
  let u (t : ℝ) := Y.symm fun i => (g i).eval t
  have hn (n : ℕ) : u n = x^n := by
    apply Y.injective
    rw [show u n = _ from rfl,Equiv.apply_symm_apply]
    funext i
    exact (hg i n).symm
  have hstep (t : ℝ) : u (t+1) = u t * x := by
    apply Y.injective
    funext i
    let F := specialize (algebraMap ℚ ℝ) (P i) (Sum.elim g (C ∘ Y x))
    have hf (a : ℝ) : F.eval a = Y (u a*x) i := by
      rw [hp]
      unfold F u
      rw [eval_specialize,Equiv.apply_symm_apply]
      congr 1
      funext j
      cases j <;> simp
    have he : (g i).comp (X+1) = F := by
      apply on_naturals
      intro n
      rw [eval_comp,eval_add,eval_X,eval_one,hf,hn,← pow_succ,hg,Nat.cast_succ]
    rw [← hf,← he,eval_comp,eval_add,eval_X,eval_one]
    exact congrFun (Y.apply_symm_apply _) _
  have hz (n : ℤ) : u n = x^n := by
    induction n using Int.induction_on with
    | zero => simpa using hn 0
    | succ n _ => simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_succ,
        zpow_add_one,zpow_natCast,pow_succ] using hn (n+1)
    | pred n ih =>
      apply mul_right_cancel (b := x)
      rw [← hstep,← zpow_add_one]
      simpa using ih
  exact ⟨g,fun n i => by rw [← hz]; exact congrFun (Y.apply_symm_apply _) _⟩

end SarnakK.PrimeTransfer.ChainLaw
