module

public import SarnakK.MixedKKaiMatrix
public import SarnakK.KaiKDivisorMoments

/-!
# Eliminating both coefficient sequences in Type II sums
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

def generators (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (C : IdlK) :=
  ∑ x ∈ centredBox e N with x ≠ 0 ∧ Ideal.span {x} = C, W x

def longPairs (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I J : IdlK) :=
  if splitAt K N < I.absNorm ∧ splitAt K N < J.absNorm then
    generators e N W (I*J) else 0

def weight (I : IdlK) : ℝ := I.absNorm

def secondMass (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) : ℝ :=
  matrixCost (window K (ceilingNorm K N)) weight (longPairs e N W) /
    ((centredBox e N).card:ℝ)^4

theorem generator_identity (e : Coordinates K) (N : ℕ)
    (l t : IdlK → ℝ) (W : 𝓞 K → ℂ) :
    pairing e N (secondSum N l t) W =
      (∑ I ∈ window K (ceilingNorm K N), (l I:ℂ) *
        ∑ J ∈ window K (ceilingNorm K N), (t J:ℂ) * generators e N W (I*J)) /
        (centredBox e N).card := by
  rw [pairing,Finset.expect_eq_sum_div_card]
  congr 1
  simp only [generators,Finset.sum_filter,Finset.mul_sum]
  conv_rhs =>
    enter [2,I]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [secondSum,hx]
  rw [secondSum,ite_eq_right hx,dconv]
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  by_cases he : I*J = Ideal.span {x}
  · rw [ite_eq_left he,ite_eq_left (show x ≠ 0 ∧ Ideal.span {x} = I*J from
      ⟨hx,he.symm⟩),Complex.ofReal_mul,mul_assoc]
  rw [ite_eq_right he,ite_eq_right (show ¬(x ≠ 0 ∧ Ideal.span {x} = I*J) from
    fun h => he h.2.symm),Complex.ofReal_zero,zero_mul,mul_zero,mul_zero]

theorem second_identity (e : Coordinates K)
    {l t : IdlK → ℝ} (ht : Tail N k l t) (W : 𝓞 K → ℂ) :
    pairing e N (secondSum N l t) W =
      (∑ I ∈ window K (ceilingNorm K N), (l I:ℂ) *
        ∑ J ∈ window K (ceilingNorm K N), (t J:ℂ) * longPairs e N W I J) /
        (centredBox e N).card := by
  rw [generator_identity]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases hi : splitAt K N < I.absNorm
  · congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    by_cases hj : splitAt K N < J.absNorm
    · rw [longPairs,ite_eq_left (show splitAt K N < I.absNorm ∧ splitAt K N < J.absNorm
        from ⟨hi,hj⟩)]
    simp [(ht J hJ).1 (le_of_not_gt hj) |>.2]
  simp [(ht I hI).1 (le_of_not_gt hi) |>.1]

theorem weight_pos {X : ℕ} (I : IdlK) (hi : I ∈ window K X) : 0 < weight I :=
  Nat.cast_pos.mpr (norm_pos (mem_window.mp hi).1)

theorem secondMass_nonneg (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) :
    0 ≤ secondMass e N W :=
  div_nonneg (matrix_nonneg weight_pos _) (by positivity)

theorem second_bound (e : Coordinates K)
    {l t : IdlK → ℝ} (ht : Tail N k l t) (W : 𝓞 K → ℂ) :
    let S := window K (ceilingNorm K N)
    ‖pairing e N (secondSum N l t) W‖^4 ≤
      (coeffCost S weight l * coeffCost S weight t)^2 * secondMass e N W := by
  dsimp only
  rw [second_identity e ht,norm_div,Complex.norm_natCast,div_pow,secondMass,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (matrix_fourth weight_pos _ _ _) (by positivity)

end SarnakK.PrimeClasses.Kai.Vaughan
