module

public import SarnakK.MarkWaveDensity

/-!
# An upper bound for the mass of a family of progressions
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem log_prime_lower (A : BallSupply K) {i : ℕ} (hi : 1 ≤ i)
    {p : 𝓞 K} (hp : p ∈ A.T (2^i)) :
    (Real.log (3/2) / 2) * ((i:ℝ)+1) ≤
      Real.log (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hd : 0 < dK := Module.finrank_pos
  have ht : (3/2:ℝ)^i ≤ (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
    refine le_trans ?_ (A.bounds _ _ hp).2.1
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have hm : (3/2:ℝ) = 3/4 * 2 := by norm_num
    rw [hm,mul_pow]
    exact mul_le_mul (pow_le_of_le_one (by norm_num) (by norm_num) (show 0 < i from hi).ne')
      (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hd.ne') (by positivity)
        (by norm_num)
  have hu := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hi' hl.le]

theorem cells_bounded (A : BallSupply K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i : ℕ in atTop, ∀ {ξ c : ℝ} {P : Finset (𝓞 K)},
      A.Cell i ξ c P → ratio K i * P.card ≤ B := by
  obtain ⟨c,hc,ht⟩ := A.count
  have hl : 0 < Real.log (3/2) / 2 := half_pos (Real.log_pos (by norm_num))
  refine ⟨(c+1) / (Real.log (3/2) / 2),by positivity,?_⟩
  have hu := ht.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hu).2 (c+1) (by linarith)] with i hi h
  simp only [Function.comp_apply,id_eq] at h
  intro ξ a P hP
  have hb : (P.card:ℝ) * (Real.log (3/2)/2 * ((i:ℝ)+1)) ≤
      (c+1) * ((2^i:ℕ):ℝ)^dK := by
    refine le_trans ?_ ((div_lt_iff₀ (by positivity)).mp h).le
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hP.1 ?_)
    · exact Finset.sum_le_sum fun _ hp => log_prime_lower A hi (hP.1 hp)
    · intro p hp _
      exact (show 0 ≤ Real.log (3/2)/2 * ((i:ℝ)+1) by positivity).trans
        (log_prime_lower A hi hp)
  rw [ratio,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hl]
  linarith only [hb]

end SarnakK.PrimeTransfer.MarkWave
