module

public import SarnakK.CharBridgeResonance

/-! # Separation and local size of the unique resonant angular mode -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def AngularQuiet (σ : ↥(normOne K) →ₜ* Circle) (C : ℝ) (n : ℕ) : Prop :=
  ∀ y : ↥(normOne K), ‖y.val.val - 1‖ < 1 / (C * (1 + (n:ℝ))) → ‖(σ y:ℂ)-1‖ ≤ 1/4

theorem unique_resonance {σ τ : ↥(normOne K) →ₜ* Circle} {ν μ : AngMode K}
    (hν : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily (σ * τ) ν x = 1)
    (hμ : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily (σ * τ) μ x = 1) : ν = μ := by
  apply DFunLike.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  have h₁ := hν y.val.val (unitNorm_pos y.val).ne'
  have h₂ := hμ y.val.val (unitNorm_pos y.val).ne'
  rw [angularFamily,angularLift,direction_normOne] at h₁ h₂
  have h : unitModeChar (σ * τ) ν y = unitModeChar (σ * τ) μ y := Subtype.ext (h₁.trans h₂.symm)
  exact mul_left_cancel (a := (σ * τ) y) h

theorem quiet_resonance {σ τ : ↥(normOne K) →ₜ* Circle} {N : ℝ}
    (hN : 1 ≤ N) (hτ : ∀ y, ‖((τ⁻¹) y:ℂ)-1‖ ≤ N * ‖y.val.val-1‖) {ν : AngMode K}
    (hφ : ∀ x, mixedEmbedding.norm x ≠ 0 → angularFamily (σ * τ) ν x = 1) :
    AngularQuiet σ (81*N) (angHeight ν) := by
  intro y hy
  have hN' := zero_lt_one.trans_le hN
  have hs := (lt_div_iff₀ (by positivity)).mp hy
  have hx : (3:ℝ)^4 * ‖y.val.val-1‖ < 1 / (1+(angHeight ν:ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hN) ?_
    linarith
  have hν : ‖(liftMode ν y:ℂ)-1‖ ≤ 1/8 := by linarith [mode_oscillation ν 4 y hx]
  have hτ' : ‖((τ⁻¹) y:ℂ)-1‖ ≤ 1/8 := by
    refine (hτ y).trans ?_
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ N*‖y.val.val-1‖)
      (le_add_of_nonneg_right (Nat.cast_nonneg (angHeight ν)))
    linarith
  rw [resonant_mode hφ y]
  exact (circle_distance_bound _ _).trans (by linarith)

end SarnakK.Hecke