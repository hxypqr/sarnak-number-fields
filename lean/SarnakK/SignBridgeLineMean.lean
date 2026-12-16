module

public import SarnakK.SignBridgeUnwrap
public import SarnakK.SignBridgePatternBound
public import SarnakK.PrimeOnly

/-!
# The nonnegative line test and its two expressions
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {P N j s k : ℕ} {f : 𝓞 K → ℂ}
    {A : Finset (𝓞 K)} [Fintype (ModRing K (period N))]

def lineTest (e : Coordinates K) (N j s : ℕ) [Fintype (ModRing K (period N))]
    {k : ℕ} (hk : 0 < k) (f : 𝓞 K → ℂ) (α : 𝓞 K) :=
  mixed (List.replicate s (lineMod N hk (j • α)))
    (extendZero (cube e N) (reduceMod K (period N)).toAddMonoidHom f)

def lineMean (e : Coordinates K) (A : Finset (𝓞 K)) (P N j s : ℕ)
    [Fintype (ModRing K (period N))] {k : ℕ} (hk : 0 < k) (f : 𝓞 K → ℂ) :=
  (∑ α ∈ A, principalMangoldt α * lineTest e N j s hk f α) / (P:ℝ)^dK

theorem lineTest_nonneg (hs : 0 < s) (hk : 0 < k) (hf : ∀ x ∈ cube e N, ‖f x‖ ≤ 1)
    (α : 𝓞 K) : 0 ≤ lineTest e N j s hk f α := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [lineTest,List.replicate_succ]
  exact mixed_nonneg _ _ _ (extendZero_norm_le _ hf)

theorem lineMean_expand (hk : 0 < k) (hf : ∀ x, x ∉ cube e N → f x = 0)
    (ha : ∀ α ∈ A, ∀ w : Fin s → Flag k, ∀ ω i,
      (e (coeff w ω • j • α) i).natAbs ≤ N) :
    lineMean e A P N j s hk f =
      𝔼 w : Fin s → Flag k, (weighted A (cube e N) j (coeff w) f).re /
        ((P:ℝ)^dK * (period N:ℝ)^dK) := by
  rw [lineMean,Finset.sum_div]
  simp only [weighted,Complex.re_sum,Finset.sum_div]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [lineTest,line_exact hk hf (ha α hα),Finset.mul_expect,Finset.expect_div]
  refine Finset.expect_congr rfl fun w _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end SarnakK.PrimeTransfer.MarkWave.Short
