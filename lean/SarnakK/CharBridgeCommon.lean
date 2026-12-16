module

public import SarnakK.CharBridgeControl
public import SarnakK.CharBridgeNear
public import SarnakK.RaisingBridgeArchWitness

/-! # Putting the common character in the admitted frequency range -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem circle_mul_distance (u v : Circle) :
    ‖((u*v : Circle):ℂ)-1‖ ≤ ‖(u:ℂ)-1‖ + ‖(v:ℂ)-1‖ := by
  rw [Circle.coe_mul,show (u:ℂ)*(v:ℂ)-1 = ((u:ℂ)-1)*(v:ℂ) + ((v:ℂ)-1) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,Circle.norm_coe,mul_one]

theorem polar_near {δ A : ℝ} (hδ : δ ≤ 1/2) (hA : 0 ≤ A)
    (hsmall : (4 + 2*(dK:ℝ))*A*δ ≤ 1/2)
    {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ}
    (hσ : ∀ y, ‖(σ y:ℂ)-1‖ ≤ A*‖y.val.val-1‖) (ht : |t| ≤ A) :
    NearChar (polarChar σ t) δ (1/2) := by
  intro x hx
  have hy := hx.le.trans hδ
  have h₁ := (hσ (direction x.val)).trans
    (mul_le_mul_of_nonneg_left (direction_distance hy) hA)
  have h₂ : ‖(Circle.exp (Real.log (mixedEmbedding.norm x.val) * t) : ℂ)-1‖ ≤
      (dK:ℝ) * (2*‖x.val-1‖) * A := by
    rw [Circle.coe_exp,mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:= Real.log (mixedEmbedding.norm x.val) * t)).trans ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (normLog_distance hy) ht (abs_nonneg _) (by positivity)
  refine (circle_mul_distance (σ (direction x.val))
    (Circle.exp (Real.log (mixedEmbedding.norm x.val) * t))).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_trans (le_of_eq (by ring :
    A * (4*‖x.val-1‖) + (dK:ℝ)*(2*‖x.val-1‖)*A =
      (4 + 2*(dK:ℝ))*A*‖x.val-1‖))
    ((mul_le_mul_of_nonneg_left hx.le (by positivity)).trans hsmall)

theorem CommonPhase.polar {X δ : ℝ} {R : ℕ} {α : 𝓞 K → ℂ}
    (hα : CommonPhase α X R) (hX : 0 < X) (hδ : δ ≤ 1/2)
    (hsmall : (4 + 2*(dK:ℝ))*X^R*δ ≤ 1/2) :
    ∃ σ : ↥(normOne K) →ₜ* Circle, ∃ t : ℝ,
      NearChar (polarChar σ t) δ (1/2) ∧ α = archPhase σ t := by
  obtain ⟨σ,t,hσ,ht,rfl⟩ := hα
  exact ⟨σ,t,polar_near hδ (by positivity) hsmall hσ ht,rfl⟩

end SarnakK.PrimeTransfer
