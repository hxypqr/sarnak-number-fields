module

public import SarnakK.MixedKKaiCorrelation

/-!
# Two weighted Cauchy inequalities for the Type II matrix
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

variable {ι : Type} {S : Finset ι} {w : ι → ℝ}

def coeffCost (S : Finset ι) (w a : ι → ℝ) : ℝ :=
  ∑ i ∈ S, a i ^ 2 / w i

def rowGram (S : Finset ι) (w : ι → ℝ) (H : ι → ι → ℂ) (j k : ι) : ℂ :=
  ∑ i ∈ S, (w i:ℂ) * H i j * conj (H i k)

def matrixCost (S : Finset ι) (w : ι → ℝ) (H : ι → ι → ℂ) :=
  ∑ j ∈ S, ∑ k ∈ S, w j * w k * ‖rowGram S w H j k‖ ^ 2

theorem cost_nonneg (hw : ∀ i ∈ S, 0 < w i) (a : ι → ℝ) :
    0 ≤ coeffCost S w a :=
  Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le

theorem matrix_nonneg (hw : ∀ i ∈ S, 0 < w i) (H : ι → ι → ℂ) :
    0 ≤ matrixCost S w H :=
  Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (hw i hi).le (hw j hj).le) (sq_nonneg _)

theorem weighted_square (hw : ∀ i ∈ S, 0 < w i) (a : ι → ℝ) (b : ι → ℂ) :
    ‖∑ i ∈ S, (a i:ℂ) * b i‖ ^ 2 ≤ coeffCost S w a * (∑ i ∈ S, w i * ‖b i‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le)
    (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) (fun i hi => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc,
    div_mul_cancel₀ _ (hw i hi).ne']

theorem weighted_gram (S : Finset ι) (w b : ι → ℝ) (H : ι → ι → ℂ) :
    ((∑ i ∈ S, w i * ‖∑ j ∈ S, (b j:ℂ) * H i j‖^2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, ((b j * b k:ℝ):ℂ) * rowGram S w H j k := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    rowGram]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem matrix_square (hw : ∀ i ∈ S, 0 < w i) (b : ι → ℝ) (H : ι → ι → ℂ) :
    (∑ i ∈ S, w i * ‖∑ j ∈ S, (b j:ℂ) * H i j‖^2)^2 ≤
      coeffCost S w b ^ 2 * matrixCost S w H := by
  have h := weighted_square (S:=S ×ˢ S) (w:=fun p => w p.1 * w p.2)
    (fun p hp => mul_pos (hw _ (Finset.mem_product.mp hp).1) (hw _ (Finset.mem_product.mp hp).2))
    (fun p => b p.1 * b p.2) (fun p => rowGram S w H p.1 p.2)
  have hcost : coeffCost (S ×ˢ S) (fun p => w p.1 * w p.2) (fun p => b p.1 * b p.2) =
      coeffCost S w b ^ 2 := by
    rw [coeffCost,Finset.sum_product,coeffCost,sq (∑ i ∈ S, b i ^ 2 / w i),Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow,div_mul_div_comm]
  rw [hcost,Finset.sum_product,← weighted_gram,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Finset.sum_product] at h
  exact h

theorem matrix_fourth (hw : ∀ i ∈ S, 0 < w i) (a b : ι → ℝ) (H : ι → ι → ℂ) :
    ‖∑ i ∈ S, (a i:ℂ) * ∑ j ∈ S, (b j:ℂ) * H i j‖ ^ 4 ≤
      (coeffCost S w a * coeffCost S w b)^2 * matrixCost S w H := by
  have h := weighted_square hw a (fun i => ∑ j ∈ S, (b j:ℂ) * H i j)
  rw [show 4 = 2 * 2 by decide,pow_mul,mul_pow,mul_assoc]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (matrix_square hw b H) (sq_nonneg _)

end SarnakK.PrimeClasses.Kai.Vaughan
