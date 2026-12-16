module

public import SarnakK.CharBridgeRademacher
public import SarnakK.CharBridgeArchNorm

/-! # The uniform estimate for translated Dedekind numerators -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


def normCost (K : Type) [Field K] [NumberField K] (A : ℝ) (Z : ℂ → ℂ) : ℝ :=
  max A (max ‖Z 1‖ (3 * discrBase K * ‖riemannZeta (5/4)‖^(Module.finrank ℚ K)))

theorem RademacherBound.norm_polynomial (h : RademacherBound K)
    {A : ℝ} (hA : 1 ≤ A) (ha : RightBound K A) {Z : ℂ → ℂ} (hZ : ZetaNumerator K Z)
    {b : ℕ} (hb : 0 < b) {φ : V → ℂ} {M : ℝ} (hm : 1 ≤ M) (hM : ArchHeight φ M)
    {χ : HeckeCharacter K} (hr : MatchesRay b φ χ) (D : Regularized χ)
    {t : ℝ} (ht : IdelicPower χ t) {s : ℂ} (hs : s.re ∈ Icc (7/8) (25/8)) :
    ‖D.F s‖ ≤ normCost K A Z * (conductorBound K b M s)^2 := by
  let z := s-(t:ℂ)*Complex.I
  let U := 3+M+|s.im|
  have hA' := zero_lt_one.trans_le hA
  have hz : z.re = s.re := by simp [z]
  have hi : |z.im| ≤ |s.im|+M := by
    simp only [z,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
    exact (abs_sub _ _).trans (add_le_add_right (ht.bound hr hM) _)
  have hu : 1 ≤ U := by unfold U; linarith [abs_nonneg s.im]
  have hd : 1 ≤ dK := Module.finrank_pos
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ : A ≤ normCost K A Z := le_max_left _ _
  have h₂ : ‖Z 1‖ ≤ normCost K A Z := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 3 * discrBase K * ‖riemannZeta (5/4)‖^dK ≤ normCost K A Z :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 0 ≤ normCost K A Z := hA'.le.trans h₁
  have hU : 1 ≤ U^dK := one_le_pow₀ hu
  have hbound : U^dK ≤ conductorBound K b M s :=
    le_mul_of_one_le_left (zero_le_one.trans hU) (one_le_pow₀ hb')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hU)
    hbound 2) h₀)
  by_cases hs' : 5/4 ≤ s.re
  · have hp : ‖s-(1+(t:ℂ)*Complex.I)‖ ≤ U := by
      rw [show s-(1+(t:ℂ)*Complex.I) = z-1 by unfold z; ring]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re,Complex.one_re,hz,abs_of_nonneg (by linarith : 0 ≤ s.re-1),
        Complex.sub_im,Complex.one_im,sub_zero]
      unfold U
      linarith [hs.2]
    have hstep : U ≤ (U^dK)^2 := by
      have he : U ≤ U^dK := by simpa using pow_le_pow_right₀ hu hd
      exact he.trans (by simpa using pow_le_pow_right₀ hU (show 1 ≤ 2 by decide))
    rw [D.normalized s (by linarith),D.norm_pole t ht.coefficient,poleFactor,norm_mul]
    exact mul_le_mul ((ha.regularized D hs').trans h₁) (hp.trans hstep) (norm_nonneg _) h₀
  rw [hZ.shift D ht]
  change ‖Z z‖ ≤ _
  by_cases he : z = 1
  · rw [he]
    exact h₂.trans (le_mul_of_one_le_right h₀ (one_le_pow₀ hU))
  have hsub : z.re ∈ Icc (7/8) (5/4) := ⟨by linarith [hs.1],by linarith⟩
  have he' : ‖z+1‖ ≤ U := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.add_re,Complex.one_re,abs_of_nonneg (by linarith [hsub.1] : 0 ≤ z.re+1),
      Complex.add_im,Complex.one_im,add_zero]
    unfold U
    linarith [hsub.2]
  exact (h.polynomial hZ hsub he hu he').trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))

end SarnakK.Hecke