module

public import SarnakK.SignBridgeCollisions
public import SarnakK.SignBridgePatternBound
public import SarnakK.PrimeOnly

/-!
# The cost of the exceptional line patterns
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Finset

omit [NumberField K] in
theorem pattern_norm {s : ℕ} (c : Finset (Fin s) → ℤ)
    {f : 𝓞 K → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (α x : 𝓞 K) :
    ‖pattern c f α x‖ ≤ 1 := by
  rw [pattern,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
  unfold vertexConj
  split
  · exact hf _
  rw [RCLike.norm_conj]
  exact hf _

theorem weighted_bound (e : Coordinates K) (A : Finset (𝓞 K)) {s : ℕ}
    (c : Finset (Fin s) → ℤ) (N j : ℕ) {f : 𝓞 K → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖weighted A (cube e N) j c f‖ ≤ (∑ α ∈ A, principalMangoldt α) * (N:ℝ)^dK := by
  rw [weighted,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun α hα => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (principalMangoldt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (principalMangoldt_nonneg _)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_cube,Nat.cast_pow] using
    (sum_le_sum (s := cube e N) (fun x _ => pattern_norm c hf (j • α) x))

theorem pattern_average {k s : ℕ} (hk : 0 < k)
    (F : (Fin s → Flag k) → ℝ) {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (h : ∀ w, F w ≤ D) (hg : ∀ w, Function.Injective (coeff w) → F w ≤ A) :
    (𝔼 w, F w) ≤ A + (4:ℝ)^s*D/k := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hp : 0 < (Fintype.card (Fin s → Flag k):ℝ) := by positivity
  let E := degenerate k s
  have hb (w : Fin s → Flag k) : F w ≤ A + if w ∈ E then D else 0 := by
    split
    · exact (h w).trans (le_add_of_nonneg_left ha)
    next hw =>
      have hi : Function.Injective (coeff w) := not_not.mp fun hn => hw (mem_filter.mpr ⟨mem_univ _,hn⟩)
      exact (hg w hi).trans_eq (add_zero _).symm
  refine (expect_le_expect (s := univ) (fun w _ => hb w)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine add_le_add_right ?_ _
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,div_le_div_iff₀ hp (by positivity)]
  have hc : (E.card:ℝ) * k ≤ (4:ℝ)^s * Fintype.card (Fin s → Flag k) := by
    have hu := degenerate_card k s
    rw [← pow_mul,mul_comm s,pow_mul,show (2:ℕ)^2 = 4 by decide] at hu
    exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hc hd]

end SarnakK.PrimeTransfer.MarkWave.Short
