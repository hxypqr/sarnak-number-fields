module

public import SarnakK.PlaneKHeis

/-!
# Local quadratic correlations with a Lipschitz tent cutoff
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Malcev
open scoped Classical BigOperators

variable {r N D C : ℕ} {ρ : ℝ} {f : ℤ → ℝ}

def tent (ρ : ℝ) (v : Fin r → ℝ) : ℂ := ((max 0 (1-‖v‖/ρ) : ℝ) : ℂ)

def LocalQuadratic (D N : ℕ) (f : ℤ → ℝ) : Prop :=
  ∃ r ≤ D, ∃ ρ : ℝ, (D:ℝ)⁻¹ ≤ ρ ∧ ρ ≤ 1/4 ∧
    ∃ (α t b c : Fin r → ℝ) (p₀ p₁ p₂ : ℝ) (Q : Fin r → Fin r → ℝ),
      (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) *
        liftedQuadratic (fun n => (n:ℝ) • α + t) (fun n => (n:ℝ) • b + c)
          (fun n => p₀+p₁*n+p₂*(n:ℝ)^2) Q (tent ρ) n‖

def LocalAt (C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → ∀ N : ℕ, 2^budget C z < N →
    ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) 3 f →
        LocalQuadratic (budget C z) N f

theorem tent_norm (hρ : 0 < ρ) (v : Fin r → ℝ) : ‖tent ρ v‖ ≤ 1 := by
  rw [tent,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem tent_support (hρ : 0 < ρ) (v : Fin r → ℝ) (hv : ρ ≤ ‖v‖) : tent ρ v = 0 := by
  have h := (one_le_div hρ).mpr hv
  rw [tent,max_eq_left (sub_nonpos.mpr h),Complex.ofReal_zero]

theorem tent_lip (hρ : 0 < ρ) (v w : Fin r → ℝ) :
    ‖tent ρ v - tent ρ w‖ ≤ ρ⁻¹*‖v-w‖ := by
  have h : |max 0 (1-‖v‖/ρ) - max 0 (1-‖w‖/ρ)| ≤ |(1-‖v‖/ρ)-(1-‖w‖/ρ)| := by
    rcases le_total 0 (1-‖v‖/ρ) with hv|hv <;>
      rcases le_total 0 (1-‖w‖/ρ) with hw|hw
    · rw [max_eq_right hv,max_eq_right hw]
    · rw [max_eq_right hv,max_eq_left hw,sub_zero,abs_of_nonneg hv]
      refine le_trans ?_ (le_abs_self _)
      linarith
    · rw [max_eq_left hv,max_eq_right hw,zero_sub,abs_neg,abs_of_nonneg hw,abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    rw [max_eq_left hv,max_eq_left hw,sub_self,abs_zero]
    exact abs_nonneg _
  rw [tent,tent,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine h.trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,abs_of_pos hρ,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

end SarnakK.Hecke.CoordinateInverse.Derivative
