module

public import SarnakK.KaiKCramerMean
public import SarnakK.KaiKCramerRoom

/-!
# The Type I term of the Cramér model

The coefficient bound is uniform in the growing sieve cutoff.
The exceptional point zero is removed from the divisor sum.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai
open NumberField Filter PrimeTransfer Cramer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem cramer_vaughan (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
    ∃ (F : Finset (Ideal (𝓞 K))) (α : Ideal (𝓞 K) → ℝ),
      (∀ I ∈ F, 0 < I.absNorm ∧ I.absNorm ≤ (⌈(N:ℝ)^((dK:ℝ)/3)⌉₊)^2 ∧
        |α I| ≤ Real.log (N:ℝ)^k) ∧
      (𝔼 x ∈ centredBox e N, |primeModel K (cutoff N) x -
        (if x = 0 then 0 else ∑ I ∈ F, if I ∣ Ideal.span {x} then α I else 0)|) ≤
          Real.exp (-(Real.log (N:ℝ)^(1/20:ℝ))) := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  obtain ⟨j,hj⟩ := reciprocal_stratum K
  refine ⟨k,?_⟩
  filter_upwards [hk,hj,divisor_room dK Module.finrank_pos,error_room k j dK,
    cutoff_le,cutoff_tendsto.eventually (eventually_ge_atTop 2),
    logN_tendsto.eventually (eventually_gt_atTop 0)] with N hp hs hD hE hle hQ hL
  obtain ⟨F,α,hF,hα⟩ := short_divisors K _ (depth N) hQ
  have hm := hp (cutoff N) hle 1
  refine ⟨F,α,fun I hi => ?_,?_⟩
  · obtain ⟨ha,hb,hc⟩ := hF I hi
    exact ⟨ha,hb.trans hD.2,hc.trans hm⟩
  simp only [← hα]
  change 0 < Real.log (N:ℝ) at hL
  refine (short_mean e hQ hD.1).trans (le_trans ?_ hE)
  exact (mul_le_mul_of_nonneg_left (hs (cutoff N) hle (depth N)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))

end SarnakK.PrimeClasses.Kai
