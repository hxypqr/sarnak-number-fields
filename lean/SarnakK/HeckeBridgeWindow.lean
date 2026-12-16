module

public import SarnakK.HeckeBridgeGrowth
public import SarnakK.HeckeBridgePair

/-!
# Uniform numerical cutoffs for the early bands

A square gap between side and prime scale ensures single hits. One
extra power of the prime scale absorbs the constant in the period.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

def gridRadius (K : Type) [Field K] [NumberField K] (b : ℕ) : ℝ :=
  Real.exp (((2^b : ℕ) : ℝ)^(Module.finrank ℚ K+1))

theorem gridRadius_tendsto (K : Type) [Field K] [NumberField K] :
    Tendsto (gridRadius K) atTop atTop := by
  apply Real.tendsto_exp_atTop.comp
  exact (tendsto_pow_atTop (Nat.succ_ne_zero (Module.finrank ℚ K))).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))))

theorem BallSupply.period_cutoff :
    ∃ N : ℕ, ∀ b i j : ℕ, N ≤ i → i ≤ b → N ≤ j → j ≤ b → i ≠ j →
      (Ideal.absNorm (bandPeriod (A.T (2^i)) (A.T (2^j))) : ℝ) ≤ gridRadius K b := by
  obtain ⟨a,ha,N,hN⟩ := A.period_budget
  have ht : Tendsto (fun b : ℕ => ((2^b : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop a))
  refine ⟨max N M,?_⟩
  intro b i j hi hi' hj hj' hij
  refine (hN b i j (le_trans (le_max_left _ _) hi) hi'
    (le_trans (le_max_left _ _) hj) hj' hij).trans ?_
  rw [gridRadius,Real.exp_le_exp,pow_succ',mul_le_mul_iff_left₀ (by positivity)]
  exact hM b (((le_max_right _ _).trans hi).trans hi')

theorem BallSupply.short_cutoff (e : Coordinates K) :
    ∃ M : ℕ, ∀ h i : ℕ, M ≤ h → h^2 ≤ 2^i → ShortBand e h (A.T (2^i)) := by
  obtain ⟨T,hT,ht⟩ := shortBand_cutoff e
  obtain ⟨M,hM⟩ := exists_nat_gt (4*T)
  refine ⟨M,?_⟩
  intro h i hh hi
  have hh' : 4*T < h := hM.trans_le (Nat.cast_le.mpr hh)
  have hp : 0 < (h : ℝ) := lt_trans (by positivity) hh'
  have h₀ : 0 < h := Nat.cast_pos.mp hp
  have hn : 1 ≤ (h : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h₀
  have hd : 1 ≤ dK := Module.finrank_pos
  have hpow : (h : ℝ) ≤ (h : ℝ)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ hn hd
  refine ht h h₀ _ ?_
  intro p hp'
  refine lt_of_lt_of_le ?_ (A.bounds (2^i) p hp').2.1
  calc
    _ < (3/4*(h : ℝ)^dK) * (h : ℝ)^dK :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = 3/4 * ((h : ℝ)^2)^dK := by rw [sq,mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hi) dK) (by norm_num)

end SarnakK.Hecke
