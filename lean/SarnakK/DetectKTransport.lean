module

public import SarnakK.DetectKResidue

/-! # Distortion by a bounded left translation in polynomial coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {x y z : X.G}

def relativeCost (s : ℕ) := 1+(1+s)*s

def transportCost (s : ℕ) := relativeCost s+(1+s)

theorem Control.change (h : Control A B) (hx : ‖X.coord x‖ ≤ (B:ℝ)^(1+s))
    (hy : ‖X.coord y‖ ≤ (B:ℝ)^(1+s)) (hz : ‖X.coord z‖ ≤ B) :
    ‖X.coord (x*z⁻¹)-X.coord (y*z⁻¹)‖ ≤
      (B:ℝ)^relativeCost s * ‖X.coord x-X.coord y‖ := by
  have hp : ‖X.coord (z⁻¹)‖ ≤ (B:ℝ)^(1+s) := by
    rw [pow_add,pow_one]
    exact (A.law.inverse le_rfl h.one hz).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law) (by positivity))
  refine (A.law.product_lip le_rfl (one_le_pow₀ h.one) hx hp hy hp le_rfl
    (by rw [sub_self,norm_zero]; exact norm_nonneg _)).trans ?_
  rw [relativeCost,pow_add (B:ℝ) 1 ((1+s)*s),pow_one,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law) (by positivity)) (norm_nonneg _)

theorem Control.relative (h : Control A B)
    (hx : ‖X.coord x‖ ≤ B) (hy : ‖X.coord y‖ ≤ B) :
    ‖X.coord (x*y⁻¹)‖ ≤ (B:ℝ)^relativeCost s * ‖X.coord x-X.coord y‖ := by
  have ht : (B:ℝ) ≤ (B:ℝ)^(1+s) := le_self_pow₀ h.one (by omega)
  have he := h.change (hx.trans ht) (hy.trans ht) hy
  rwa [mul_inv_cancel,A.law.zero,sub_zero] at he

theorem Control.conjugate (h : Control A B)
    (hz : ‖X.coord z‖ ≤ B) (hx : ‖X.coord x‖ ≤ 1) :
    ‖X.coord (z*x*z⁻¹)‖ ≤ (B:ℝ)^transportCost s * ‖X.coord x‖ := by
  have ht : (B:ℝ) ≤ (B:ℝ)^(1+s) := le_self_pow₀ h.one (by omega)
  have hc : (lawCost (Fintype.card X.I) s M:ℝ)*B^s ≤ (B:ℝ)^(1+s) := by
    rw [pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.law) (by positivity)
  have he := h.change ((A.law.product le_rfl h.one hz (hx.trans h.one)).trans hc)
    (hz.trans ht) hz
  rw [mul_inv_cancel,A.law.zero,sub_zero] at he
  have h₁ := A.law.product_lip (x := z) (y := x) (a := z) (b := 1) le_rfl h.one
    hz (hx.trans h.one) hz (by rw [A.law.zero,norm_zero]; positivity)
    (δ := ‖X.coord x‖) (by rw [sub_self,norm_zero]; exact norm_nonneg _)
    (by rw [A.law.zero,sub_zero])
  rw [mul_one] at h₁
  rw [transportCost,pow_add,mul_assoc ((B:ℝ)^relativeCost s)]
  exact he.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (by positivity))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
