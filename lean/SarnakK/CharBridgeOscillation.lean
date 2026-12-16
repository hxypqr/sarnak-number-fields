module

public import SarnakK.CharBridgeCommon
public import SarnakK.AngularHeight

/-! # Local oscillation at a fixed fraction of the angular scale -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem square_circle_control (z : Circle) (hz : ‖(z:ℂ)-1‖ ≤ 1/2) :
    (3/2:ℝ)*‖(z:ℂ)-1‖ ≤ ‖((z^2:Circle):ℂ)-1‖ := by
  have h : 3/2 ≤ ‖(z:ℂ)+1‖ := by
    have h₂ := norm_sub_le ((z:ℂ)+1) ((z:ℂ)-1)
    rw [show (z:ℂ) + 1 - (z - 1) = 2 by ring] at h₂
    norm_num at h₂
    linarith
  rw [Circle.coe_pow,show (z:ℂ)^2-1 = ((z:ℂ)+1)*(z-1) by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem square_unit_control (x : ↥(normOne K)) (hx : ‖x.val.val-1‖ ≤ 1) :
    ‖(x^2).val.val-1‖ ≤ 3*‖x.val.val-1‖ := by
  have h : ‖x.val.val + 1‖ ≤ 3 := by
    have he := norm_add_le (x.val.val - 1) (2:V)
    rw [show x.val.val - 1 + 2 = x.val.val + 1 by ring] at he
    have h₂ : ‖(2:V)‖ ≤ 2 := by
      rw [← one_add_one_eq_two]
      simpa only [norm_one,one_add_one_eq_two] using norm_add_le (1:V) 1
    linarith
  change ‖x.val.val^2-1‖ ≤ _
  rw [show x.val.val^2-1 = (x.val.val+1)*(x.val.val-1) by ring]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

def liftMode (ν : AngMode K) : ↥(normOne K) →ₜ* Circle :=
  ν.comp ⟨QuotientGroup.mk' (normUnits K).range, QuotientGroup.continuous_mk⟩

theorem mode_oscillation (ν : AngMode K) (n : ℕ) (x : ↥(normOne K))
    (hx : (3:ℝ)^n * ‖x.val.val-1‖ < 1 / (1 + (angHeight ν:ℝ))) :
    (3/2:ℝ)^n * ‖(liftMode ν x:ℂ)-1‖ ≤ 1/2 := by
  have hb : ‖x.val.val-1‖ < 1 / (1 + (angHeight ν:ℝ)) :=
    lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))) hx
  have hz : ‖(liftMode ν x:ℂ)-1‖ ≤ 1/2 := angHeight_le ν _ ⟨x,hb,rfl⟩
  induction n generalizing x with
  | zero => simpa using hz
  | succ n ih =>
    have hx' : ‖x.val.val-1‖ ≤ 1 :=
      hb.le.trans ((div_le_one (by positivity)).mpr (by simp))
    have hy : (3:ℝ)^n * ‖(x^2).val.val-1‖ < 1 / (1 + (angHeight ν:ℝ)) :=
      (mul_le_mul_of_nonneg_left (square_unit_control x hx') (by positivity)).trans_lt (by
        rw [← mul_assoc,← pow_succ]; exact hx)
    have hb' : ‖(x^2).val.val-1‖ < 1 / (1 + (angHeight ν:ℝ)) :=
      lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))) hy
    have hh := ih (x^2) hy hb' (angHeight_le ν _ ⟨x^2,hb',rfl⟩)
    rw [map_pow] at hh
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (square_circle_control _ hz) (by positivity)).trans hh

end SarnakK.Hecke