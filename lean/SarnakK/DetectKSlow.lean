module

public import SarnakK.DetectKInitialPath

/-! # Smooth polynomial residuals on short arithmetic progressions -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Lifting.Interpolation Polynomial
open scoped Classical BigOperators

variable {E : Polynomial ℝ} {d L B t D n : ℕ}

def slowCost (d : ℕ) := (d+1)*2^d*(d+1)

theorem slow_value (hL : 0 < L) (he : E.natDegree ≤ d)
    (hs : ∀ j, |E.coeff j| ≤ B/(L:ℝ)^j) (ht : t < L) :
    |E.eval (t:ℝ)| ≤ (↑((d+1)*B):ℝ) := by
  rw [eval_range he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (d+1), (B:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_pow,Nat.abs_cast]
      exact (mul_le_mul (hs j) (pow_le_pow_left₀ (Nat.cast_nonneg t)
        (Nat.cast_le.mpr ht.le) j) (by positivity) (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]

theorem slow_eval (hL : 0 < L) (he : E.natDegree ≤ d)
    (hs : ∀ j, |E.coeff j| ≤ B/(L:ℝ)^j) (ht : t < L) (hn : D*n ≤ L) :
    |E.eval ((t+D*n:ℕ):ℝ) - E.eval (t:ℝ)| ≤ (slowCost d*B*D*n:ℕ)/(L:ℝ) := by
  rw [eval_range he,eval_range he,← Finset.sum_sub_distrib,Nat.cast_add,Nat.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h₁ : (t:ℝ) ≤ L := Nat.cast_le.mpr ht.le
  have h₂ : (D:ℝ)*n ≤ L := by exact_mod_cast hn
  have hm : max |(t:ℝ)+D*n| |(t:ℝ)| ≤ 2*L := by
    rw [abs_of_nonneg (by positivity),Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  calc
    _ ≤ ∑ _j ∈ Finset.range (d+1),
        (B:ℝ)*(D*(n:ℝ))*(d+1:ℕ)*2^d/L := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul]
      cases j with
      | zero =>
        rw [pow_zero,pow_zero,sub_self,abs_zero,mul_zero]
        positivity
      | succ j =>
        have hj' : j+1 ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        refine (mul_le_mul (hs _) (abs_pow_sub_pow_le ..) (abs_nonneg _) (by positivity)).trans ?_
        rw [add_sub_cancel_left,abs_of_nonneg (by positivity),Nat.succ_sub_one]
        calc
          _ ≤ (B:ℝ)/L^(j+1)*(D*(n:ℝ)*(d+1:ℕ)*(2*L:ℝ)^j) := by
            gcongr
            omega
          _ = (B:ℝ)*(D*(n:ℝ))*(d+1:ℕ)*2^j/L := by
            rw [pow_succ,mul_pow]
            field_simp
          _ ≤ _ := by gcongr <;> norm_num <;> omega
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,slowCost]
      push_cast
      ring

end SarnakK.PrimeTransfer.MarkWave.OneParameter
