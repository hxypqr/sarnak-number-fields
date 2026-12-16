module

public import SarnakK.MixedKKaiConvolution

/-!
# Vaughan's identity for the von Mangoldt weight of a nonzero ideal

This form separates the small term, a logarithmic Type I sum, an
ordinary Type I sum, and a bilinear term with both norms above U.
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

def logNorm (C : IdlK) := Real.log (C.absNorm:ℝ)

def low (U : ℕ) (f : IdlK → ℝ) (I : IdlK) := if I.absNorm ≤ U then f I else 0

def high (U : ℕ) (f : IdlK → ℝ) (I : IdlK) := if U < I.absNorm then f I else 0

theorem triangle_log (hC : C ∈ window K X) (f : IdlK → ℝ) :
    triangle X f lambda C =
      divisorMean f C * logNorm C - divisorMean (fun I => f I * logNorm I) C := by
  have he : divisorMean f C * logNorm C - divisorMean (fun I => f I * logNorm I) C =
      divisorMean (fun I => f I*(logNorm C-logNorm I)) C := by
    simp only [divisorMean,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [he,triangle_conv hC]
  unfold dconv
  conv_rhs => rw [divisorMean,← divisor_sum hC]
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases hd : I ∣ C
  · obtain ⟨D,hD⟩ := hd
    have hi := (mem_window.mp hI).1
    have hj : D ≠ 0 := ne_zero_of_dvd_ne_zero (mem_window.mp hC).1 ⟨I,hD.trans (mul_comm ..)⟩
    rw [conv_row hC _ _ hI hD.symm,ite_eq_left (show I ∣ C from ⟨_,hD⟩),
      divisorMean,lambda_sum hj,hD,logNorm,logNorm,map_mul,Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (norm_pos hi).ne') (Nat.cast_ne_zero.mpr (norm_pos hj).ne'),
      add_sub_cancel_left]
  rw [conv_empty hd,ite_eq_right hd]

theorem triangle_split (X U : ℕ) (f g : IdlK → ℝ) (C : IdlK) :
    triangle X f g C = triangle X (low U f) g C + triangle X f (low U g) C -
      triangle X (low U f) (low U g) C + triangle X (high U f) (high U g) C := by
  unfold triangle
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  by_cases hi : I.absNorm ≤ U <;> by_cases hj : J.absNorm ≤ U <;>
    simp [low,high,← not_le,hi,hj]

def alpha (X U : ℕ) (I : IdlK) :=
  low U mu I * logNorm I + dconv X (low U lambda) (low U mu) I

def bilinear (X U : ℕ) (C : IdlK) :=
  dconv X (high U lambda) (divisorMean (high U mu)) C

theorem identity (hC : C ∈ window K X) (U : ℕ) :
    lambda C = low U lambda C + divisorMean (low U mu) C * logNorm C -
      divisorMean (alpha X U) C + bilinear X U C := by
  have h := triangle_split X U lambda mu C
  rw [triangle_mu hC,triangle_mu hC,triangle_comm X lambda (low U mu),
    triangle_log hC,triangle_mean hC,triangle_conv hC] at h
  have he : divisorMean (alpha X U) C =
      divisorMean (fun I => low U mu I * logNorm I) C +
      divisorMean (dconv X (low U lambda) (low U mu)) C := by
    rw [divisorMean]
    simp only [alpha,Finset.sum_add_distrib]
    rfl
  rw [he,bilinear,h]
  ring

theorem principal_identity {x : 𝓞 K} (hx : x ≠ 0) (hX : (Ideal.span {x}).absNorm ≤ X)
    (U : ℕ) :
    let C := Ideal.span {x}
    principalMangoldt x = (if C.absNorm ≤ U then principalMangoldt x else 0) +
      divisorMean (low U mu) C * logNorm C - divisorMean (alpha X U) C + bilinear X U C := by
  intro C
  have hC : C ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  have h := identity (mem_window.mpr ⟨hC,hX⟩) U
  rw [low,lambda_principal hx] at h
  exact h

end SarnakK.PrimeClasses.Kai.Vaughan
