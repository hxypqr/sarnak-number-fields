module

public import SarnakK.KaiKBallAverage

/-!
# The averaged Cramér weight on all translates of a short box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K


namespace BallSieve

theorem short_room (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (N:ℝ) ≤ H * Real.log (N:ℝ)^2 →
      1 < H ∧ ((cutoff N:ℝ)+2)^(depth N+1) < H ∧
      truncation N / H ≤ (Real.log (N:ℝ)^A)⁻¹ := by
  filter_upwards [cutoff_room ((A+1)+2),logN_tendsto.eventually (eventually_gt_atTop 1)]
    with N h hL H hH
  let L := Real.log (N:ℝ)
  change 1 < L at hL
  have hl : 0 < L := zero_lt_one.trans hL
  have hr : truncation N * L^(A+1) ≤ H := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 2)
    rw [mul_assoc,← pow_add]
    exact h.2.trans hH
  have ht : 1 ≤ truncation N :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff N)])
  have ht' : truncation N < H :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right (zero_lt_one.trans_le ht)
      (one_lt_pow₀ hL (Nat.succ_ne_zero A))) hr
  refine ⟨by exact_mod_cast (ht.trans_lt ht'),?_,?_⟩
  · refine lt_of_le_of_lt ?_ ht'
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff N)]) (by omega)
  rw [← one_div,div_le_div_iff₀ (zero_lt_one.trans_le (ht.trans ht'.le))
    (pow_pos hl A),one_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL.le (Nat.le_succ _))
    (zero_le_one.trans ht)) hr

theorem model_average (e : Coordinates K) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, (N:ℝ) ≤ H * Real.log (N:ℝ)^2 → ∀ x : 𝓞 K,
      |(∑ y ∈ centredBox e H, primeModel K (cutoff N) (x+y)) -
        (centredBox e H).card * (dedekindZeta_residue K)⁻¹| ≤
        (Real.log (N:ℝ)^A)⁻¹ * (centredBox e H).card := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  obtain ⟨j,hj⟩ := sieve_exp_polylog dK
  filter_upwards [short_room (k+j+A+1),cutoff_room (k+j+A+1),hk,hj,cutoff_le,
    logN_tendsto.eventually (eventually_ge_atTop 1),
    logN_tendsto.eventually (eventually_ge_atTop (price K * (2*loss dK 0+2+0)))]
    with N hr hQ hM hf hN hL hbig H hH x
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hl := zero_lt_one.trans_le hL
  let Z := Real.exp (2 * ∑ p ∈ sievePrimes (cutoff N), a K 0 singleton (base x) p)
  have hZ : Z ≤ L^j :=
    hf _ (fun p hp => ⟨(mem_sieve hp).1,(mem_sieve hp).2.trans hN⟩)
      _ (fun p hp => failure_le K _ (mem_sieve hp).1)
  have hq : (2:ℝ)^depth N = (cutoff N:ℝ) := by simp [cutoff]
  have he : Z / (2:ℝ)^depth N ≤ L^j * (L^(k+j+A+1))⁻¹ := by
    rw [hq,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hZ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ.1)
  obtain ⟨h₀,h₁,hδ⟩ := hr H hH
  refine (shifted_bound e x h₀ h₁).trans ?_
  rw [mul_div_assoc 2]
  have hcost := absorb_cost k j A (price_nonneg (K:=K)) (le_refl (0:ℝ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (loss_nonneg dK 0)) hL
    (by positivity) measureReal_nonneg (mass_le e (by omega : 0 < H))
    (hM _ hN 1) hδ he (show (0:ℝ) ≤ 0 * (L^(k+j+A+1))⁻¹ by simp) hbig
  rw [add_zero] at hcost
  exact hcost

end BallSieve
end SarnakK.PrimeClasses.Kai
