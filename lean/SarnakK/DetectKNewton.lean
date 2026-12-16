module

public import SarnakK.DetectKSquareScheme
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Reconstructing an ordinary polynomial from truncated forward differences -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}

open Polynomial Interpolation
variable {s d j q : ℕ} {p u : Polynomial ℝ}


open scoped fwdDiff

def falling (n : ℕ) := C ((n.factorial:ℝ)⁻¹) * descPochhammer ℝ n

theorem falling_degree (n : ℕ) : (falling n).natDegree ≤ n := by
  unfold falling
  exact natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

theorem falling_eval (k n : ℕ) : (falling k).eval (n:ℝ) = n.choose k := by
  rw [falling,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]

theorem reconstruct (f : ℕ → ℝ) (d : ℕ)
    (h : ∀ i, d < i → (fwdDiff 1)^[i] f = 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n:ℝ) := by
  let c (i : ℕ) := (fwdDiff 1)^[i] f 0
  let p := ∑ i ∈ Finset.range (d+1), falling i * C (c i)
  refine ⟨p,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact (falling_degree i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  intro n
  let a := fun i : ℕ => (n.choose i:ℝ)*c i
  have he : f n = ∑ i ∈ Finset.range (n+1), a i := by
    simpa only [nsmul_eq_mul,Nat.cast_id,mul_one,zero_add,a,c] using shift_eq_sum_fwdDiff_iter 1 f n 0
  rw [he]
  unfold p
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,falling_eval]
  change _ = ∑ i ∈ Finset.range (d+1), a i
  rcases le_total n d with hn|hn
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
    intro i _ hi
    have h' : n < i := by rw [Finset.mem_range] at hi; omega
    simp [a,Nat.choose_eq_zero_of_lt h']
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro i _ hi
  have h' : d < i := by rw [Finset.mem_range] at hi; omega
  simp [a,c,h i h']

end SarnakK.PrimeTransfer.MarkWave.OneParameter
