module

public import SarnakK.FourierRadial
public import SarnakK.AngularDecay
public import SarnakK.RadialSupport
public import SarnakK.MellinSup

/-!
# Estimates on the periodized profile before taking Fourier coefficients

The same translation bounds, on the profile and its fourth radial
derivative, control all angular coefficients and their Mellin costs.
The comparison constant depends only on the support annulus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def radialProfile (τ : ↥(normOne K) →ₜ* Circle) (W : C(V, ℂ))
    (hW : HasCompactSupport W) (r : ℝ) : C(AngQuot K, ℂ) :=
  if hr : 0 < r then twistedPeriod τ (radialSlice W r) (radialSlice_compact W hW hr)
  else 0

def translationBound (F : ℝ → C(AngQuot K, ℂ)) (k : ℕ) (L : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ‖F t‖ ≤ L ∧
    ∀ n : ℕ, ∀ x ∈ angBall K n, ‖(CompactFourier.difference x)^[k] (F t)‖ ≤
      L / (1 + (n : ℝ)) ^ k

variable [MeasurableSpace (AngQuot K)] (μ : Measure (AngQuot K))

theorem radialCoeff_eq (τ : ↥(normOne K) →ₜ* Circle) (W : C(V, ℂ))
    (hW : HasCompactSupport W) (ν : AngMode K) :
    radialCoeff μ τ W hW ν = fun t => CompactFourier.coeff μ (radialProfile τ W hW t) ν := by
  funext t
  by_cases ht : 0 < t
  · rw [radialCoeff,radialProfile,dite_eq_left ht,dite_eq_left ht]
  · simp [radialCoeff,radialProfile,ht,CompactFourier.coeff]

variable [BorelSpace (AngQuot K)] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem profile_bound {r R : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ (τ : ↥(normOne K) →ₜ* Circle) (W : C(V, ℂ)) (hW : HasCompactSupport W),
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    ∀ L : ℝ, 0 ≤ L →
    ContDiff ℝ ∞ (radialProfile τ W hW) →
    translationBound (radialProfile τ W hW) k L →
    translationBound (CompactFourier.radialMap^[4] (radialProfile τ W hW)) k L →
    (∀ i, ContDiff ℝ ∞ (radialCoeff μ τ W hW i)) ∧
    (∀ i t, 0 < t → ‖radialCoeff μ τ W hW i t‖ ≤ D * L / (1 + (angHeight i : ℝ)) ^ k) ∧
    (∀ i, mellinCost (radialCoeff μ τ W hW i) ≤ D * L / (1 + (angHeight i : ℝ)) ^ k) := by
  obtain ⟨C,hC,h⟩ := mellinCost_sup (R := R) hr
  have h4 : (1:ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨C * 4 ^ k, one_le_mul_of_one_le_of_one_le hC h4,?_⟩
  intro τ W hW hsup L hL hf hd hd4
  have hs (i : AngMode K) : ContDiff ℝ ∞ (radialCoeff μ τ W hW i) := by
    rw [radialCoeff_eq]
    exact CompactFourier.coeff_smooth μ _ hf i
  have hb (i : AngMode K) (t : ℝ) (ht : 0 < t) :
      ‖radialCoeff μ τ W hW i t‖ ≤ 4 ^ k * L / (1 + (angHeight i : ℝ)) ^ k := by
    rw [radialCoeff_eq]
    exact angular_decay μ _ k (hd t ht).1 (hd t ht).2 i
  refine ⟨hs,fun i t ht => (hb i t ht).trans ?_,fun i => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC) hL) (by positivity)
  · rw [mul_assoc, mul_div_assoc]
    refine h _ (hs i) (radialCoeff_support μ τ W hW hsup i) _ (by positivity) (hb i) ?_
    intro t ht
    rw [radialCoeff_eq,CompactFourier.coeff_radial μ _ hf i 4]
    exact angular_decay μ _ k (hd4 t ht).1 (hd4 t ht).2 i

end SarnakK.Hecke
