module

public import SarnakK.BallSupply

/-!
# Entropy and periods of the sampled prime ball

The dictionary has sublinear logarithmic size on the analytic scale
P^d/log P. The actual number of prime labels may vary. The CRT
period is finite even when distinct labels have the same norm.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology NumberField PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

structure BallCodes (A : BallSupply K) where
  P : ℕ → ℕ
  large : Tendsto P atTop atTop
  available : ∀ n, Nonempty ↥(A.T (P n))
  J : ℕ → Type
  [codes : ∀ n, Fintype (J n)]
  [oneCode : ∀ n, Nonempty (J n)]
  f : ∀ n, J n → 𝓞 K → ℝ
  bounded : ∀ᶠ n in atTop, ∀ j x, |f n j x| ≤ 1
  rate : Tendsto (fun n => Real.log (Fintype.card (J n)) * Real.log (P n : ℝ) /
    (P n : ℝ) ^ Module.finrank ℚ K) atTop (𝓝 0)

variable {A : BallSupply K} (D : BallCodes A)

theorem BallCodes.entropy :
    letI := D.codes
    Tendsto (fun n => Real.log (Fintype.card (D.J n)) /
      Fintype.card ↥(A.T (D.P n))) atTop (𝓝 0) := by
  let _ := D.codes
  let _ := D.oneCode
  obtain ⟨c,hc,hcount⟩ := A.lower
  have ht : Tendsto (fun n => (D.P n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp D.large
  have hz := D.rate.div_const c
  rw [zero_div] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards with n
    have hJ : (1 : ℝ) ≤ Fintype.card (D.J n) := by
      exact_mod_cast (show 1 ≤ Fintype.card (D.J n) from Fintype.card_pos)
    exact div_nonneg (Real.log_nonneg hJ) (Nat.cast_nonneg _)
  filter_upwards [D.large.eventually hcount,ht.eventually (eventually_gt_atTop 1)] with n hn hp
  have hP := zero_lt_one.trans hp
  have hlog := Real.log_pos hp
  have hJ : (1 : ℝ) ≤ Fintype.card (D.J n) := by
    exact_mod_cast (show 1 ≤ Fintype.card (D.J n) from Fintype.card_pos)
  rw [Fintype.card_coe]
  change c * (D.P n : ℝ)^dK / Real.log (D.P n : ℝ) ≤ (A.T (D.P n)).card at hn
  refine (div_le_div_of_nonneg_left (Real.log_nonneg hJ) (by positivity) hn).trans_eq ?_
  field_simp

@[implicit_reducible] def BallSupply.single (A : BallSupply K) (n : ℕ) (i : ↥(A.T n)) :
    Fintype (𝓞 K ⧸ principalRow (A.T n) i) :=
  @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff _).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr (A.bounds n i.val i.property).1.ne_zero))

@[implicit_reducible] def BallSupply.period (A : BallSupply K) (n : ℕ) :
    Fintype (𝓞 K ⧸ (⨅ i, principalRow (A.T n) i)) :=
  letI := A.single n
  let hc := principal_primes_coprime (A.T n) (fun p hp => (A.bounds n p hp).1) (A.inj n)
  Fintype.ofEquiv _ (Ideal.quotientInfRingEquivPiQuotient (principalRow (A.T n)) hc).toEquiv.symm

end SarnakK.Hecke
