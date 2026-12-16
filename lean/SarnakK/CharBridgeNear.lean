module

public import SarnakK.CharBridgePolar

/-! # A near-trivial character has bounded radial frequency -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def NearChar (γ : Vˣ →ₜ* Circle) (δ A : ℝ) : Prop :=
  ∀ x : Vˣ, ‖x.val-1‖ < δ → ‖(γ x:ℂ)-1‖ ≤ A

theorem polarChar_ray (σ : ↥(normOne K) →ₜ* Circle) (t s : ℝ) :
    polarChar σ t (positiveRay K s) = Circle.exp ((dK:ℝ) * s * t) := by
  have hd : direction (1:V) = 1 := direction_normOne (1:↥(normOne K))
  change σ (direction (Real.exp s • (1:V))) *
    Circle.exp (Real.log (mixedEmbedding.norm (Real.exp s • (1:V))) * t) = _
  rw [direction_smul (Real.exp_pos s),hd,map_one,one_mul,mixedEmbedding.norm_smul,
    map_one,mul_one,abs_of_pos (Real.exp_pos _),Real.log_pow,Real.log_exp]

theorem near_radial {σ : ↥(normOne K) →ₜ* Circle} {t δ A : ℝ}
    (h : NearChar (polarChar σ t) δ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : A ≤ 1) :
    |t| ≤ 8/δ := by
  by_contra! ht
  have hp : 0 < |t| := (by positivity : 0 < 8/δ).trans ht
  have hn := abs_pos.mp hp
  have hd : (1:ℝ) ≤ dK := by exact_mod_cast (Module.finrank_pos : 0 < dK)
  have hD : 0 < (dK:ℝ) := by linarith
  let s := Real.pi / ((dK:ℝ)*t)
  have hs : |s| < δ/2 := by
    unfold s
    rw [abs_div,abs_of_pos Real.pi_pos,abs_mul,abs_of_pos hD,
      div_lt_iff₀ (by positivity)]
    have h₁ := (div_lt_iff₀ hδ).mp ht
    have h₂ : |t| ≤ (dK:ℝ)*|t| := le_mul_of_one_le_left hp.le hd
    nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_left h₂ hδ.le]
  have hu : ‖(positiveRay K s).val - 1‖ < δ := by
    change ‖Real.exp s • (1:V) - 1‖ < _
    rw [show Real.exp s • (1:V) - 1 = (Real.exp s - 1) • (1:V) by
      rw [sub_smul,one_smul],_root_.norm_smul,Real.norm_eq_abs,norm_one,mul_one]
    exact (Real.abs_exp_sub_one_le (by linarith : |s| ≤ 1)).trans_lt (by linarith)
  have hc := (h _ hu).trans hA
  have he : (dK:ℝ)*s*t = Real.pi := by unfold s; field_simp
  rw [polarChar_ray,he,Circle.coe_exp,Complex.exp_pi_mul_I,
    show (-1:ℂ) - 1 = -2 by norm_num,norm_neg] at hc
  norm_num at hc

theorem near_polar {γ : Vˣ →ₜ* Circle} {δ A : ℝ}
    (h : NearChar γ δ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : A ≤ 1) :
    ∃ t : ℝ, |t| ≤ 8/δ ∧ γ = polarChar (angularPart γ) t := by
  obtain ⟨t,ht⟩ := polar_decomposition γ
  exact ⟨t,near_radial (ht ▸ h : NearChar (polarChar (angularPart γ) t) δ A) hδ hδ' hA,ht⟩

end SarnakK.PrimeTransfer
