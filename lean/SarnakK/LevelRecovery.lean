module

public import SarnakK.DyadicLevels
public import SarnakK.PrimeRecovery

/-!
# A conditional endpoint using the finite level argument

The prime supply is used twice. The arithmetic input for the separated
tests is the construction of level families. Recovery of mixed rows
from the predicted products is still a distinct hypothesis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem both_of_levels_and_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hypothesis K → PrimeWindows K)
    (hu : ∀ T : ℕ → Finset (𝓞 K), MitsuiLower T id atTop →
      (∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n)) →
      (∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
        (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc
          (3/4 * (n : ℝ)^Module.finrank ℚ K) (5/4 * (n : ℝ)^Module.finrank ℚ K)) →
      ∀ e : Coordinates K, DyadicLevels T e (pulledTests e W))
    (hp : PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨T,hT,_,hinj,hprime,_⟩ := hs hK Set.univ univ_mem
    refine both_of_sparse_and_mixtures hi ?_
      (mixtures_of_predicted_rows (origin_of_prime_windows (hs hK)) hp)
    intro _ e
    exact sparse_of_separated (sparse_of_levels T e hT hinj hprime
      (hu T hT hinj hprime e))
  exact ⟨fun hK => (hmain hK).1 hK, fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
