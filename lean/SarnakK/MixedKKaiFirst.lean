module

public import SarnakK.MixedKKaiSlices

/-!
# Coefficient-free Type I sums over ideals and norm thresholds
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

def firstRow (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (j : ℕ) (I : IdlK) :=
  ∑ x ∈ centredBox e N with
    x ≠ 0 ∧ I ∣ Ideal.span {x} ∧ j < (Ideal.span {x}).absNorm, W x

def firstMass (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (j : ℕ) : ℝ :=
  (∑ I ∈ window K ((splitAt K N)^2), ‖firstRow e N W j I‖) /
    (centredBox e N).card

theorem first_identity (e : Coordinates K) (N : ℕ)
    (a : IdlK → ℝ) (j : ℕ) (W : 𝓞 K → ℂ) :
    pairing e N (slice N a j) W =
      (∑ I ∈ window K ((splitAt K N)^2), (a I:ℂ) * firstRow e N W j I) /
        (centredBox e N).card := by
  rw [pairing,Finset.expect_eq_sum_div_card]
  congr 1
  simp only [firstRow,Finset.sum_filter,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [slice,hx]
  by_cases hj : j < (Ideal.span {x}).absNorm
  · rw [slice,ite_eq_left hj,firstSum,ite_eq_right hx,Complex.ofReal_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hi : I ∣ Ideal.span {x}
    · rw [ite_eq_left hi,ite_eq_left (show x ≠ 0 ∧ I ∣ Ideal.span {x} ∧
        j < (Ideal.span {x}).absNorm from ⟨hx,hi,hj⟩)]
    rw [ite_eq_right hi,ite_eq_right (show ¬ (x ≠ 0 ∧ I ∣ Ideal.span {x} ∧
      j < (Ideal.span {x}).absNorm) from fun h => hi h.2.1),Complex.ofReal_zero,zero_mul,mul_zero]
  simp only [slice,hj,and_false,↓reduceIte,Complex.ofReal_zero,zero_mul,mul_zero,
    Finset.sum_const_zero]

theorem first_bound (e : Coordinates K)
    {a : IdlK → ℝ} {B : ℝ} (ha : ∀ I ∈ window K ((splitAt K N)^2), |a I| ≤ B)
    (j : ℕ) (W : 𝓞 K → ℂ) :
    ‖pairing e N (slice N a j) W‖ ≤ B * firstMass e N W j := by
  rw [first_identity,norm_div,Complex.norm_natCast,firstMass,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun I hi => ?_)) (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha I hi) (norm_nonneg _)

theorem log_bound {e : Coordinates K} {W : 𝓞 K → ℂ} {B : ℝ}
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N)
    (hB : ∀ j < ceilingNorm K N, firstMass e N W j ≤ B) :
    ‖pairing e N (logPart N) W‖ ≤ Real.log (ceilingNorm K N:ℝ) * B := by
  rw [pairing_slice h,← logStep_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logStep_nonneg j)]
  refine mul_le_mul_of_nonneg_left ?_ (logStep_nonneg j)
  exact (first_bound e (fun I _ => low_mu_le _ I) j W).trans
    ((one_mul _).le.trans (hB j (Finset.mem_range.mp hj)))

theorem ordinary_bound (e : Coordinates K) {a : IdlK → ℝ}
    (ha : Short N k a) (W : 𝓞 K → ℂ) :
    ‖pairing e N (firstSum N a) W‖ ≤ Real.log (N:ℝ)^k * firstMass e N W 0 := by
  rw [← slice_zero]
  exact first_bound e ha _ W

end SarnakK.PrimeClasses.Kai.Vaughan
