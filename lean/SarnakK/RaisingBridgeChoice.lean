module

public import SarnakK.RaisingBridgeConcentration

/-!
# A sample list of logarithmic length in the number of tests

The positive and negative exponential tests are summed before
choosing one list. For centered coordinates bounded by two, length
m with m η² at least 32 log(2 times the test count) suffices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] (w : I → ℝ)

set_option maxHeartbeats 700000 in
theorem simultaneous_sample (hn : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (f : J → I → ℝ) (h₀ : ∀ j, ∑ i, w i * f j i = 0)
    (h₂ : ∀ j i, |f j i| ≤ 2) {m : ℕ} {η : ℝ} (he : 0 < η) (he' : η ≤ 4)
    (hm : 32 * log (2 * Fintype.card J) ≤ (m : ℝ) * η^2) :
    ∃ a : Fin m → I, ∀ j, |∑ k, f j (a k)| ≤ m * η := by
  let t := η / 16
  let S (a : Fin m → I) (j : J) := ∑ k, f j (a k)
  let Φ (a : Fin m → I) (j : J) := exp (t * S a j) + exp (-t * S a j)
  have ht : 0 < t := by unfold t; positivity
  have ht' : |t| ≤ 1/4 := by rw [abs_of_pos ht]; unfold t; linarith only [he']
  have hu (j : J) : ∑ a, listWeight w m a * Φ a j ≤ 2 * exp (m * (8 * t^2)) := by
    simp only [Φ,S,mul_add,Finset.sum_add_distrib]
    rw [two_mul]
    refine add_le_add (list_mgf w hn h1 (f j) (h₀ j) (h₂ j) ht' m) ?_
    simpa only [neg_sq] using list_mgf w hn h1 (f j) (h₀ j) (h₂ j)
      (t := -t) (by rwa [abs_neg]) m
  have ha : ∑ a, listWeight w m a * ∑ j, Φ a j ≤
      (2 * Fintype.card J) * exp (m * (8 * t^2)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => hu j) (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  obtain ⟨a,h⟩ := weighted_pick (listWeight w m)
    (fun a => Finset.prod_nonneg fun k _ => hn (a k)) (listWeight_total w h1 m)
    (fun a => ∑ j, Φ a j) ha
  refine ⟨a,fun j => ?_⟩
  have hΦ : exp (t * |S a j|) ≤ Φ a j := by
    unfold Φ
    rcases le_total 0 (S a j) with h'|h'
    · rw [abs_of_nonneg h']
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h',mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hp : 0 < (2 * Fintype.card J : ℝ) := by positivity
  have hh := hΦ.trans ((Finset.single_le_sum (f := Φ a)
    (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) (Finset.mem_univ j)).trans h)
  have hs := log_le_log (exp_pos _) hh
  rw [log_exp,log_mul hp.ne' (exp_pos _).ne',log_exp] at hs
  change |S a j| ≤ _
  refine le_of_mul_le_mul_left (hs.trans ?_) ht
  unfold t
  linarith only [hm]

end SarnakK.PrimeTransfer
