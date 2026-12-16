module

public import SarnakK.KaiKResidueSieve
public import SarnakK.KaiKCramerRoom

/-!
# Stretched logarithmic saving for all Cramér residue sums
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
variable {e : Coordinates K} {N l q M k Q : ℕ} {z t : 𝓞 K}

theorem truncation_rebate :
    ∀ᶠ N : ℕ in atTop, truncation N / N ≤ ((2:ℝ)⁻¹)^depth N := by
  filter_upwards [Cramer.divisor_room 7 (by decide),cutoff_tendsto.eventually
    (eventually_ge_atTop 2),eventually_gt_atTop 0] with N hd hq hn
  have hk : 1 ≤ depth N := by
    by_contra! h
    rw [cutoff,show depth N = 0 by omega,pow_zero] at hq
    omega
  have hc : ((cutoff N + 2)^(2*depth N+1))*cutoff N ≤ N := by
    have hu : cutoff N+2 ≤ cutoff N^2 := by nlinarith
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)).trans (le_trans ?_ hd.1)
    rw [← pow_mul,← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [inv_pow,show (2:ℝ)^depth N = cutoff N by simp [cutoff],← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold truncation
  exact_mod_cast hc

theorem modulus_room {v : ℝ} (hv : 0 < v) (hv' : v < 1/20) :
    ∀ᶠ N : ℕ in atTop, budget N v ≤ cutoff N := by
  filter_upwards [Cramer.error_room 0 0 0,saving_gap hv hv'] with N h h'
  have hq : (0:ℝ) < cutoff N := by unfold cutoff; positivity
  have hh : (cutoff N:ℝ)⁻¹ ≤ saving N (1/20) := by
    simpa only [pow_zero,one_mul,mul_one,inv_pow,Nat.cast_pow,Nat.cast_ofNat,
      cutoff,saving,level] using h
  rw [budget,Nat.ceil_le]
  have h₁ := hh.trans (h'.trans (by linarith [saving_pos N v] : saving N v / 5 ≤ saving N v))
  rw [saving,Real.exp_neg] at h₁
  exact (inv_le_inv₀ hq (Real.exp_pos _)).mp h₁

theorem model_uniform (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ cutoff N → ∀ (z a : R) (l : ℕ),
      l ≤ 2*N+1 →
      |(∑ x ∈ row e l q z a, primeModel K (cutoff N) (z+x)) -
        rowMean K l q * mainFactor q a| ≤ 2*saving N (1/20) * boxSize e N := by
  obtain ⟨b,hb⟩ := primeModel_polylog K
  obtain ⟨j,hj⟩ := sieve_exp_polylog dK
  filter_upwards [hb,hj,truncation_rebate,cutoff_le,Cramer.error_room b 0 (1+5*dK),
    Cramer.error_room b j 1,eventually_gt_atTop 0] with N hb' hj' hr hq h₁ h₂ hn
  intro q hp hp' z a l hl
  let P := free q (cutoff N)
  let L := Real.log (N:ℝ)
  let Z := ((2:ℝ)⁻¹)^depth N
  have hL : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hZ : 0 < Z := by unfold Z; positivity
  have he (i) (hi : i ∈ P) : i.Prime ∧ i ≤ N :=
    ⟨(mem_sieve (Finset.mem_filter.mp hi).1).1,
      (mem_sieve (Finset.mem_filter.mp hi).1).2.trans hq⟩
  have hs : Real.exp (2*∑ i ∈ P, prob K i) ≤ L^j :=
    hj' P he (prob K) fun i hi => prob_le K (he i hi).1
  have hc : 2*(21:ℝ)^dK ≤ (2:ℝ)^(1+5*dK) := by
    rw [pow_add,pow_one,pow_mul]
    gcongr
    norm_num
  have hh : L^b * (2*21^dK) * (truncation N / N) ≤ saving N (1/20) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hr
      (by unfold truncation; positivity) (by positivity)).trans ?_
    simpa only [L,saving,level,pow_zero,mul_one] using h₁
  have ht : L^b * 2 * (Z * Real.exp (2*∑ i ∈ P, prob K i)) ≤ saving N (1/20) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hZ.le)
      (by positivity : 0 ≤ L^b*2)).trans ?_
    simpa only [L,Z,saving,level,pow_one] using h₂
  have hbox := (boxSize_pos e N).le
  refine (model_sieve e z a hn hl hp hp' (depth N)).trans ?_
  change |primeModel K (cutoff N) 1| * (boxSize e N *
    (2*21^dK * (truncation N / N) + 2*Z*Real.exp (2*∑ i ∈ P, prob K i))) ≤ _
  have hu : |primeModel K (cutoff N) 1| ≤ L^b := hb' _ hq _
  refine (mul_le_mul_of_nonneg_right hu (by unfold truncation; positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh hbox,mul_le_mul_of_nonneg_right ht hbox]

#print axioms model_uniform

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
