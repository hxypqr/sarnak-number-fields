module

public import SarnakK.MixedKKaiVaughan

/-!
# Support and magnitude of the coefficients in Vaughan's identity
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


variable {C D I : Ideal (𝓞 K)} {X U : ℕ}

theorem logNorm_nonneg (hC : C ≠ 0) : 0 ≤ logNorm C :=
  Real.log_nonneg (by exact_mod_cast norm_pos hC)

theorem logNorm_le (hC : C ∈ window K X) : logNorm C ≤ Real.log (X:ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr (norm_pos (mem_window.mp hC).1))
    (Nat.cast_le.mpr (mem_window.mp hC).2)

theorem low_mu_le (U : ℕ) (I : IdlK) : |low U mu I| ≤ 1 := by
  unfold low
  split
  · exact mu_le _
  simp

theorem high_mu_le (U : ℕ) (I : IdlK) : |high U mu I| ≤ 1 := by
  unfold high
  split
  · exact mu_le _
  simp

theorem low_lambda_le (U : ℕ) (hI : I ≠ 0) : |low U lambda I| ≤ lambda I := by
  unfold low
  split
  · exact (abs_of_nonneg (lambda_nonneg hI)).le
  rw [abs_zero]
  exact lambda_nonneg hI

theorem high_lambda_le (U : ℕ) (hI : I ∈ window K X) :
    |high U lambda I| ≤ Real.log (X:ℝ) := by
  have hi := (mem_window.mp hI).1
  refine le_trans ?_ ((lambda_le hi).trans (logNorm_le hI))
  unfold high
  split
  · exact (abs_of_nonneg (lambda_nonneg hi)).le
  rw [abs_zero]
  exact lambda_nonneg hi

theorem mixed_le (hC : C ∈ window K X) (U : ℕ) :
    |dconv X (low U lambda) (low U mu) C| ≤ logNorm C := by
  rw [logNorm,← lambda_sum (mem_window.mp hC).1,← divisor_sum hC]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun I hI => ?_)
  by_cases hd : I ∣ C
  · obtain ⟨D,hD⟩ := hd
    rw [conv_row hC _ _ hI hD.symm,ite_eq_left (show I ∣ C from ⟨_,hD⟩),abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (low_mu_le _ _)).trans
      (low_lambda_le U (mem_window.mp hI).1)
  rw [conv_empty hd,ite_eq_right hd,abs_zero]

theorem alpha_le (hC : C ∈ window K X) (U : ℕ) :
    |alpha X U C| ≤ 2 * Real.log (X:ℝ) := by
  have h₁ : |low U mu C * logNorm C| ≤ logNorm C := by
    rw [abs_mul,abs_of_nonneg (logNorm_nonneg (mem_window.mp hC).1)]
    exact mul_le_of_le_one_left (logNorm_nonneg (mem_window.mp hC).1) (low_mu_le _ _)
  rw [alpha,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h₁.trans (logNorm_le hC))
    ((mixed_le hC U).trans (logNorm_le hC)))

theorem alpha_support (h : U^2 < C.absNorm) (X : ℕ) : alpha X U C = 0 := by
  have hu : U ≤ U^2 := Nat.le_self_pow (by decide) _
  rw [alpha,low,ite_eq_right (not_le.mpr (hu.trans_lt h)),zero_mul,zero_add,dconv]
  refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun D _ => ?_
  by_cases hi : I*D = C
  · rw [ite_eq_left hi]
    by_cases hI : I.absNorm ≤ U
    · have hD : ¬ D.absNorm ≤ U := by
        intro hd
        apply h.not_ge
        rw [← hi,map_mul,sq]
        exact Nat.mul_le_mul hI hd
      simp [low,hD]
    simp [low,hI]
  exact ite_eq_right hi

theorem high_mean_le (U : ℕ) (C : IdlK) :
    |divisorMean (high U mu) C| ≤ (divisors C).card := by
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun I _ => high_mu_le U I).trans ?_)
  simp

theorem high_mean_zero (hC : C ≠ 0) (h : C.absNorm ≤ U) :
    divisorMean (high U mu) C = 0 :=
  Finset.sum_eq_zero fun _ hi => ite_eq_right
    (not_lt.mpr ((norm_le hC ((mem_divisors hC).mp hi)).trans h))

theorem sum_on_support (hC : C ∈ window K X) (f : IdlK → ℝ)
    (hs : ∀ I, U^2 < Ideal.absNorm I → f I = 0) :
    divisorMean f C =
      ∑ I ∈ window K (U^2), if I ∣ C then (if I ∈ window K X then f I else 0) else 0 := by
  rw [divisorMean,← Finset.sum_filter]
  have hc := (mem_window.mp hC).1
  have hsub : (window K (U^2)).filter (· ∣ C) ⊆ divisors C :=
    fun _ hi => (mem_divisors hc).mpr (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun I hi => (ite_eq_left
      (window_dvd hC (Finset.mem_filter.mp hi).2)).symm
  intro I hi hn
  have hd := (mem_divisors hc).mp hi
  exact hs I (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr
    ⟨mem_window.mpr ⟨ne_zero_of_dvd_ne_zero hc hd,h⟩,hd⟩))

end SarnakK.PrimeClasses.Kai.Vaughan
