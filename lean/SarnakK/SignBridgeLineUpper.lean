module

public import SarnakK.SignBridgeCollisionCost
public import SarnakK.SignBridgeLineMean
public import SarnakK.RowSignWeights

/-!
# A bound on the line test using the selected rational modulus
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {P N j s k m : ℕ} {f : 𝓞 K → ℂ}
    {A : Finset (𝓞 K)} [Fintype (ModRing K (period N))] [Fintype (LatticeClass (j:𝓞 K))]

set_option maxHeartbeats 900000 in
theorem lineMean_upper (hP : 0 < P) (hN : 0 < N) (hj : 0 < j)
    (hm : 0 < m) (hn : N ≤ j*m) (hn' : j*m ≤ 2*N) (hk : 0 < k)
    (hu : ∀ x, ‖f x‖ ≤ 1) (hf : ∀ x, x ∉ cube e N → f x = 0)
    (ha : ∀ α ∈ A, ∀ w : Fin s → Flag k, ∀ ω i,
      (e (coeff w ω • j • α) i).natAbs ≤ N)
    {D ε L : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε) (hL : 0 ≤ L)
    (hw : (∑ α ∈ A, principalMangoldt α) ≤ D * (P:ℝ)^dK)
    (hes : Estimates e A (2*m) P (s*k) s ε L) :
    lineMean e A P N j s hk f ≤
      ε + L * sliceAverage (cube e N) (j:𝓞 K) (2^s) f + (4:ℝ)^s*D/k := by
  let W := ε + L * sliceAverage (cube e N) (j:𝓞 K) (2^s) f
  have hW : 0 ≤ W := by
    have ht : 0 ≤ sliceAverage (cube e N) (j:𝓞 K) (2^s) f := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^s ≠ 0 by positivity)
      rw [hn]
      exact sliceAverage_nonneg _ _ _ _
    unfold W
    positivity
  have hq : 0 < period N := by unfold period; positivity
  rw [lineMean_expand hk hf ha]
  refine pattern_average hk _ hW hD ?_ ?_
  · intro w
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    refine (Complex.re_le_norm _).trans ((weighted_bound e A _ _ _ hu).trans ?_)
    exact mul_le_mul hw (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (show N ≤ period N by unfold period; omega)) _) (by positivity) (by positivity)
  · intro w hi
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    refine (Complex.re_le_norm _).trans
      ((hes.apply hj hm hn hL hi (coeff_empty w) (coeff_bound w) hu hf).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (mul_nonneg hW (by positivity))
    exact_mod_cast (show j*(2*m) ≤ period N by rw [mul_left_comm,period]; omega)

end SarnakK.PrimeTransfer.MarkWave.Short
