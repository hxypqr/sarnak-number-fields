module

public import SarnakK.MixedKKaiMu
public import SarnakK.MixedKKaiLambda

/-!
# Truncated ideal convolutions

The common finite window only sets a ceiling on the norm. It introduces
no boundary error in identities for an ideal inside that window.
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


variable {C D I : Ideal (𝓞 K)} {X : ℕ}

def divisorMean (g : IdlK → ℝ) (C : IdlK) := ∑ D ∈ divisors C, g D

def dconv (X : ℕ) (f g : IdlK → ℝ) (C : IdlK) : ℝ :=
  ∑ I ∈ window K X, ∑ D ∈ window K X, if I*D = C then f I * g D else 0

def triangle (X : ℕ) (f g : IdlK → ℝ) (C : IdlK) : ℝ :=
  ∑ I ∈ window K X, ∑ D ∈ window K X, if I*D ∣ C then f I * g D else 0

theorem conv_row (hC : C ∈ window K X) (f g : IdlK → ℝ)
    (hI : I ∈ window K X) (he : I*D = C) :
    (∑ J ∈ window K X, if I*J = C then f I*g J else 0) = f I*g D := by
  have hd : D ∈ window K X := window_dvd hC ⟨I,(mul_comm ..).trans he |>.symm⟩
  rw [Finset.sum_eq_single_of_mem D hd,ite_eq_left he]
  intro J _ h
  exact ite_eq_right (fun he' => h (mul_left_cancel₀ (mem_window.mp hI).1 (he'.trans he.symm)))

theorem conv_empty (h : ¬ I ∣ C) (X : ℕ) (f g : IdlK → ℝ) :
    (∑ J ∈ window K X, if I*J = C then f I*g J else 0) = 0 :=
  Finset.sum_eq_zero fun J _ => ite_eq_right (fun he => h ⟨J,he.symm⟩)

theorem triangle_conv (hC : C ∈ window K X) (f g : IdlK → ℝ) :
    triangle X f g C = dconv X f (divisorMean g) C := by
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases hi : I ∣ C
  · obtain ⟨D,hD⟩ := hi
    have hd : D ∈ window K X := window_dvd hC ⟨I,hD.trans (mul_comm ..)⟩
    rw [conv_row hC _ _ hI hD.symm,divisorMean,← divisor_sum hd g,Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hD,mul_dvd_mul_iff_left (mem_window.mp hI).1,mul_ite,mul_zero]
  rw [conv_empty hi]
  exact Finset.sum_eq_zero fun J _ => ite_eq_right (fun h => hi (dvd_of_mul_right_dvd h))

theorem triangle_mean (hC : C ∈ window K X) (f g : IdlK → ℝ) :
    triangle X f g C = divisorMean (dconv X f g) C := by
  rw [divisorMean,← divisor_sum hC]
  unfold dconv
  simp only [Finset.ite_sum_zero]
  unfold triangle
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2,I]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  by_cases h : I*J ∣ C
  · rw [Finset.sum_eq_single_of_mem (I*J) (window_dvd hC h),ite_eq_left h,
      ite_eq_left h,ite_eq_left rfl]
    intro D _ hn
    simp [Ne.symm hn]
  rw [ite_eq_right h]
  refine (Finset.sum_eq_zero fun D _ => ?_).symm
  by_cases hd : D ∣ C
  · have hn : I*J ≠ D := by rintro rfl; exact h hd
    simp [hd,hn]
  exact ite_eq_right hd

theorem triangle_comm (X : ℕ) (f g : IdlK → ℝ) (C : IdlK) :
    triangle X f g C = triangle X g f C := by
  unfold triangle
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by
    rw [mul_comm I J,mul_comm (g I)]

theorem triangle_mu (hC : C ∈ window K X) (f : IdlK → ℝ) :
    triangle X f mu C = f C := by
  rw [triangle_conv hC,dconv,Finset.sum_eq_single_of_mem C hC]
  · rw [conv_row hC _ _ hC (mul_one C),divisorMean,mu_sum one_ne_zero,ite_eq_left rfl,mul_one]
  intro I hI h
  by_cases hi : I ∣ C
  · obtain ⟨D,hD⟩ := hi
    have hd : D ≠ 0 := ne_zero_of_dvd_ne_zero (mem_window.mp hC).1 ⟨I,hD.trans (mul_comm ..)⟩
    have hn : D ≠ 1 := by
      intro he
      rw [he,mul_one] at hD
      exact h hD.symm
    rw [conv_row hC _ _ hI hD.symm,divisorMean,mu_sum hd,ite_eq_right hn,mul_zero]
  exact conv_empty hi _ _ _

end SarnakK.PrimeClasses.Kai.Vaughan
