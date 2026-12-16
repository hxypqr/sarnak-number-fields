module

public import SarnakK.MixedKKaiCorrelation

/-!
# Removing the Type I logarithm by summation over norm thresholds
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def logStep (j : ℕ) : ℝ :=
  Real.log ((j+1:ℕ):ℝ) - Real.log (j:ℝ)

theorem logStep_nonneg (j : ℕ) : 0 ≤ logStep j := by
  by_cases h : j = 0
  · simp [logStep,h]
  exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by norm_cast; omega))

theorem logStep_sum (M : ℕ) :
    ∑ j ∈ Finset.range M, logStep j = Real.log (M:ℝ) := by
  simpa only [logStep,Nat.cast_zero,Real.log_zero,sub_zero] using
    Finset.sum_range_sub (fun i => Real.log (i:ℝ)) M

theorem logStep_threshold {M n : ℕ} (h : n ≤ M) :
    (∑ j ∈ Finset.range M, if j < n then logStep j else 0) =
      Real.log (n:ℝ) := by
  rw [← logStep_sum]
  symm
  refine (Finset.sum_congr rfl (g := fun j => if j < n then logStep j else 0)
    (fun j hj => (ite_eq_left (Finset.mem_range.mp hj)).symm)).trans ?_
  refine Finset.sum_subset (Finset.range_mono h) ?_
  exact fun j _ hj => ite_eq_right (mt Finset.mem_range.mpr hj)

def slice (N : ℕ) (a : IdlK → ℝ) (j : ℕ) (x : 𝓞 K) : ℝ :=
  if j < (Ideal.span {x}).absNorm then firstSum N a x else 0

theorem slice_zero (N : ℕ) (a : IdlK → ℝ) : slice N a 0 = firstSum N a := by
  funext x
  by_cases hx : x = 0
  · simp [slice,firstSum,hx]
  exact ite_eq_left (norm_pos (mt Ideal.span_singleton_eq_bot.mp hx))

theorem slice_sum {x : 𝓞 K} (h : (Ideal.span {x}).absNorm ≤ ceilingNorm K N) :
    logPart N x = ∑ j ∈ Finset.range (ceilingNorm K N),
      logStep j * slice N (low (splitAt K N) mu) j x := by
  rw [logPart,logNorm,← logStep_threshold h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold slice
  split <;> simp [mul_comm]

theorem pairing_slice {e : Coordinates K}
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N)
    (W : 𝓞 K → ℂ) :
    pairing e N (logPart N) W = ∑ j ∈ Finset.range (ceilingNorm K N),
      (logStep j:ℂ) * pairing e N (slice N (low (splitAt K N) mu) j) W := by
  unfold pairing
  simp only [Finset.expect_eq_sum_div_card,← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [slice_sum (h x hx),Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_assoc]

end SarnakK.PrimeClasses.Kai.Vaughan
