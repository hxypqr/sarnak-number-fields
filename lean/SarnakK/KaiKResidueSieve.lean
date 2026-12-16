module

public import SarnakK.KaiKResidueSubset

/-!
# Uniform elementary sieve on every residue class in a translated cube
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

theorem row_le (K : Type) [Field K] [NumberField K] (e : Coordinates K)
    (hq : 0 < q) (hl : l ≤ 2*N+1) : rowMean K l q ≤ boxSize e N := by
  have ht : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  unfold rowMean
  refine (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ ht))).trans ?_
  rw [boxSize,centredBox_card,Nat.floor_natCast]
  exact_mod_cast Nat.pow_le_pow_left hl _

theorem subset_price (hq : q ≤ Q) {A : Finset ℕ} (ha : A ⊆ free q Q) (hk : A.card ≤ k) :
    (↑(q*∏ i ∈ A, i:ℕ):ℝ) ≤ ((Q:ℝ)+2)^(k+1) := by
  have hh : (q:ℝ) ≤ Q+2 := (Nat.cast_le.mpr hq).trans (by linarith)
  rw [Nat.cast_mul,Nat.cast_prod,pow_succ']
  refine mul_le_mul hh ?_ (by positivity) (by positivity)
  refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg i) (fun i hi =>
    (Nat.cast_le.mpr (mem_sieve (Finset.mem_filter.mp (ha hi)).1).2).trans
      (show (Q:ℝ) ≤ Q+2 by linarith))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (by linarith) hk

theorem row_sieve (e : Coordinates K) (z a : R) (hn : 0 < N) (hl : l ≤ 2*N+1)
    (hq : 0 < q) (hQ : q ≤ Q) (k : ℕ) :
    |(∑ x ∈ row e l q z a, ∏ i ∈ free q Q, (1-localBad i (z+x))) -
        rowMean K l q * (∏ i ∈ free q Q, (1-prob K i))| ≤
      boxSize e N * (2*21^dK * (((Q:ℝ)+2)^(2*k+1)/N) +
        2 * ((2:ℝ)⁻¹)^k * Real.exp (2*∑ i ∈ free q Q, prob K i)) := by
  let P := free q Q
  let V := rowMean K l q
  let E := 2*21^dK * boxSize e N * ((Q:ℝ)+2)^(k+1) / N
  have hv : 0 ≤ V := by unfold V rowMean; positivity
  have hb := (boxSize_pos e N).le
  have he : 0 ≤ E := by unfold E; positivity
  have h (A : Finset ℕ) (ha : A ⊆ P) (hk : A.card ≤ k) :
      |(∑ x ∈ row e l q z a, ∏ i ∈ A, localBad i (z+x)) -
        V * (∏ i ∈ A, prob K i)| ≤ E := by
    apply (subset_bound e z a hn hl hq ha).trans
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (boxSize_lower e N) (by positivity)) (subset_price hQ ha hk)
      (by positivity) (by positivity)) (by positivity)
  have hs := KaiSieve.sieve (row e l q z a) P (fun i x => localBad i (z+x)) (prob K)
    hv he k (fun _ _ _ _ => localBad_range ..)
    (fun i _ => Set.Ico_subset_Icc_self (prob_range K i)) h
  have hc : (P.card:ℝ)+1 ≤ Q+2 := by
    have h' : P.card ≤ Q+1 := (Finset.card_filter_le _ _).trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    exact_mod_cast (by omega : P.card+1 ≤ Q+2)
  rw [zpow_neg,zpow_natCast,←inv_pow] at hs
  refine hs.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc k) he)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (row_le K e hq hl) (by positivity)) (by positivity))
      (by positivity))).trans_eq ?_)
  unfold E P
  rw [show 2*k+1 = k+(k+1) by omega,pow_add]
  ring

theorem model_sieve (e : Coordinates K) (z a : R) (hn : 0 < N) (hl : l ≤ 2*N+1)
    (hq : 0 < q) (hQ : q ≤ Q) (k : ℕ) :
    |(∑ x ∈ row e l q z a, primeModel K Q (z+x)) -
        rowMean K l q * mainFactor q a| ≤
      |primeModel K Q 1| * (boxSize e N * (2*21^dK * (((Q:ℝ)+2)^(2*k+1)/N) +
        2 * ((2:ℝ)⁻¹)^k * Real.exp (2*∑ i ∈ free q Q, prob K i))) := by
  have he := Finset.sum_congr (rfl : row e l q z a = row e l q z a)
    (fun x hx => model_class hq hQ (Finset.mem_filter.mp hx).2)
  rw [he,← Finset.mul_sum,← normalizer_main q Q a,mul_left_comm (rowMean K l q),
    ←mul_sub,abs_mul]
  exact mul_le_mul (normalizer_bound hq hQ a)
    (row_sieve e z a hn hl hq hQ k) (abs_nonneg _) (abs_nonneg _)

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
