module

public import SarnakK.MixedKKaiHarmonic

/-!
# Expressing coefficient-free correlations as harmonic ideal averages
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

def firstRate (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (j : ℕ) (I : IdlK) :=
  ‖firstRow e N W j I‖ * weight I / boxSize e N

def gramRate (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I : IdlK) :=
  harmonic (window K (ceilingNorm K N)) (gramScale e N W I)

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J : Ideal (𝓞 K)}

theorem firstRate_upper (hp : Packed e N) (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1)
    (hi : I ≠ 0) (j : ℕ) : firstRate e N W j I ≤ Real.log (N:ℝ)^1 := by
  rw [firstRate,pow_one,div_le_iff₀ (boxSize_pos e N)]
  exact (le_div_iff₀ (positive_weight hi)).mp ((firstRow_bound hW j I).trans (hp I hi))

theorem firstMass_eq (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (j : ℕ) :
    firstMass e N W j =
      harmonic (window K ((splitAt K N)^2)) (firstRate e N W j) := by
  rw [firstMass,harmonic,Finset.sum_div]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [firstRate,div_right_comm,mul_div_cancel_right₀ _ (weight_pos I hi).ne',boxSize]

theorem secondMass_eq (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) :
    let S := window K (ceilingNorm K N)
    secondMass e N W =
      harmonic S (fun I => harmonic S (fun J => gramScale e N W I J ^ 2)) := by
  dsimp only
  rw [secondMass,matrixCost,harmonic,Finset.sum_div]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [harmonic,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun J hj => ?_
  have hi' := weight_pos I hi
  have hj' := weight_pos J hj
  have hb := boxSize_pos e N
  rw [gramScale,show ((centredBox e N).card:ℝ) = boxSize e N from rfl]
  unfold gram
  field_simp

theorem gramRate_upper (hL : 0 ≤ Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (ht : total (window K (ceilingNorm K N)) ≤ Real.log (N:ℝ)^3)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1)
    (hi : I ≠ 0) : gramRate e N W I ≤ Real.log (N:ℝ)^(k+2+3) := by
  rw [gramRate,pow_add]
  exact (harmonic_bound (fun J hj => gram_scale_upper hL hp hf hW hi
    (mem_window.mp hj).1)).trans (mul_le_mul_of_nonneg_left ht (pow_nonneg hL _))

theorem secondMass_upper (hL : 0 ≤ Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) :
    secondMass e N W ≤ Real.log (N:ℝ)^(k+2) *
      harmonic (window K (ceilingNorm K N)) (gramRate e N W) := by
  rw [secondMass_eq]
  unfold gramRate harmonic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hi => ?_
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J hj => ?_) (weight_pos I hi).le
  dsimp only
  rw [← mul_div_assoc,sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (gram_scale_upper hL hp hf hW (mem_window.mp hi).1 (mem_window.mp hj).1)
    (gramScale_nonneg ..)) (weight_pos J hj).le

end SarnakK.PrimeClasses.Kai.Vaughan
