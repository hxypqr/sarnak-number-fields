module

public import SarnakK.MixedKNoSlope
public import SarnakK.MixedKDisplacement
public import SarnakK.PhaseKLifts

/-!
# A common polynomial scale for the packet inequalities
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate


namespace PacketScale

variable {U T Y δ r d B C W Z ε : ℝ}

theorem upper (hu : 128 ≤ U) (ht : U^20 ≤ T) (hr : 0 ≤ r) (hr' : r ≤ U)
    (hd' : d ≤ U) (hδ : 0 ≤ δ) (hδ' : δ ≤ (T*U^20)⁻¹) :
    d*(U^6*(2*Real.pi*T*U^8+r)*(2*δ)) ≤ 1/4 := by
  have h : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have hT := (one_le_pow₀ h (n:=20)).trans ht
  have ht' : 0 < T := by linarith
  have hr₀ : r ≤ T*U^8 := hr'.trans ((le_self_pow₀ h (by decide : 8 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hT))
  have hπ : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  calc
    _ ≤ U*(U^6*(8*T*U^8+T*U^8)*(2*(T*U^20)⁻¹)) := by gcongr
    _ = 18 / U^5 := by field_simp; ring
    _ ≤ 1/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_self_pow₀ h (by decide : 5 ≠ 0)]

theorem lower (hu : 128 ≤ U) (ht : U^20 ≤ T) (hr : r ≤ U) :
    16/(T*U^6)⁻¹ + r < 2*Real.pi*T*U^8 := by
  have h : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have hT := (one_le_pow₀ h (n:=20)).trans ht
  have ht' : 0 < T := by linarith
  have hr₀ : r ≤ T*U^6 := hr.trans ((le_self_pow₀ h (by decide : 6 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hT))
  rw [div_inv_eq_mul]
  calc
    _ ≤ 17*(T*U^6) := by linarith
    _ < U^2*(T*U^6) := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ = 1*T*U^8 := by ring
    _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]

theorem accuracy (hu : 128 ≤ U) (ht : U^20 ≤ T) (hr : 0 ≤ r) (hr' : r ≤ U)
    (hd' : d ≤ U) (hb : 0 ≤ B) (hb' : B ≤ U) :
    U^6*(2*Real.pi*(U^8)⁻¹+d*(r*(B/T))) ≤ 1/2 := by
  have h : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have ht' : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hπ : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have ht₁ : U^11 ≤ T := (pow_le_pow_right₀ h (by decide : 11 ≤ 20)).trans ht
  calc
    _ ≤ U^6*(8*(U^8)⁻¹+U*(U*(U/U^11))) := by gcongr
    _ = 9 / U^2 := by field_simp; ring
    _ ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

theorem density (hu : 128 ≤ U) (hy : 0 < Y) (hc' : C ≤ U)
    (hz : 0 ≤ Z) (hz' : Z ≤ U*Y) (hw : 0 ≤ W) (hw' : W ≤ U*Y)
    (he : 0 ≤ ε) (he' : ε ≤ 4/U^5) :
    4*(C/U^6*Z^2+ε^2*W*Z) < U⁻¹*Y^2 := by
  have h : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have he₀ := he'.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ h (by decide : 3 ≤ 5)))
  calc
    _ ≤ 4*(U/U^6*(U*Y)^2+(4/U^3)^2*(U*Y)*(U*Y)) := by gcongr
    _ = ((4*U+64)/U^4)*Y^2 := by field_simp; ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [← one_div,div_lt_div_iff₀ (by positivity) h₀]
      have h₁ : U^3 ≤ U^4 := pow_le_pow_right₀ h (by decide)
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg U)]

end PacketScale
end SarnakK.PrimeTransfer.ArchPeriod
