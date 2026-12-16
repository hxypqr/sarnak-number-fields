module

public import SarnakK.RowBridgeBernstein
public import SarnakK.RaisingBridgeMixture

/-!
# Simultaneous concentration for a finite weighted law

The dictionary mixture has arbitrary real coefficients. Taking the
product law on sample lists and summing exponential tests produces
one list that succeeds on every coordinate at once.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ)

theorem weighted_pick (hn : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (f : I → ℝ) {b : ℝ} (h : ∑ i, w i * f i ≤ b) : ∃ i, f i ≤ b := by
  by_contra! ht
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! hc
    have hs := Finset.sum_nonpos (s := Finset.univ) fun i _ => hc i
    linarith only [hs,h1]
  have hs : ∑ i, w i * b < ∑ i, w i * f i := by
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (ht j).le (hn j)) ?_
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (ht i) hi⟩
  rw [← Finset.sum_mul,h1,one_mul] at hs
  exact (not_lt.mpr h) hs

theorem weighted_mgf (hn : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (f : I → ℝ) (h₀ : ∑ i, w i * f i = 0)
    (h₂ : ∀ i, |f i| ≤ 2) {t : ℝ} (ht : |t| ≤ 1/4) :
    ∑ i, w i * exp (t * f i) ≤ exp (8 * t^2) := by
  have hu (i : I) : exp (t * f i) ≤ 1 + t * f i + 8 * t^2 := by
    have hs : |t * f i| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul ht (h₂ i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hsq : f i ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (h₂ i) 2
      norm_num [sq_abs] at h
      exact h
    refine (RecordFit.exp_upper_quadratic ((le_abs_self _).trans hs)).trans ?_
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hn i)) ?_
  simp only [mul_add,mul_one,Finset.sum_add_distrib,mul_left_comm (w _) t,
    ← Finset.mul_sum,← Finset.sum_mul,h1,h₀,mul_zero,add_zero,one_mul]
  rw [add_comm]
  exact add_one_le_exp _

def listWeight (m : ℕ) (a : Fin m → I) := ∏ k, w (a k)

theorem listWeight_total (h1 : ∑ i, w i = 1) (m : ℕ) :
    ∑ a, listWeight w m a = 1 := by
  have h := Fintype.prod_sum (fun _ : Fin m => w)
  simpa only [listWeight,h1,Finset.prod_const_one] using h.symm

theorem list_mgf (hn : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (f : I → ℝ) (h₀ : ∑ i, w i * f i = 0)
    (h₂ : ∀ i, |f i| ≤ 2) {t : ℝ} (ht : |t| ≤ 1/4) (m : ℕ) :
    ∑ a, listWeight w m a * exp (t * ∑ k, f (a k)) ≤ exp (m * (8 * t^2)) := by
  have h := Fintype.prod_sum (fun (_ : Fin m) (i : I) => w i * exp (t * f i))
  simp only [Finset.prod_mul_distrib,← exp_sum,← Finset.mul_sum] at h
  unfold listWeight
  rw [← h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (exp_pos _).le)
    (weighted_mgf w hn h1 f h₀ h₂ ht) m

end SarnakK.PrimeTransfer
