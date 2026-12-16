module

public import SarnakK.PlaneKTranslate

/-!
# Bounding the image of the fixed comparison box in the time lattice
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw

def chartRadius (e : Coordinates K) (L U : ℝ) : ℝ :=
  max 1 (‖(arch_time_coordinates e).choose‖*L*(4*U))

theorem chartTime_mem (e : Coordinates K) {H X L U : ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hr : 2*U ≤ X/H)
    {z : 𝓞 K} (hz : z ∈ annulus K L X) {v : J → ℝ} (hv : ‖v‖ ≤ U) :
    ‖chartTime e z (X/H) v - rawTime e z‖ ≤ chartRadius e L U * H := by
  have ht : 0 < X/H := by positivity
  have h₀ : ‖(X/H)⁻¹ • v‖ ≤ (X/H)⁻¹ * U := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have h₁ : ‖expValue K ((X/H)⁻¹ • v)-1‖ ≤ 4*((X/H)⁻¹*U) := by
    exact (expCoord_dist (h₀.trans ((inv_mul_le_iff₀ ht).mpr (by linarith)))).trans
      (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have h₂ := mixedBand_size ((mixedBand_iff_annulus hX).mpr hz)
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hX),inv_mul_le_iff₀ hX] at h₂
  rw [chartTime,← (arch_time_coordinates e).choose_spec z,← map_sub]
  refine ((arch_time_coordinates e).choose.le_opNorm _).trans ?_
  rw [← mul_sub_one]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity))) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le)
  exact le_of_eq (by field_simp)

end SarnakK.PrimeTransfer.ArchPeriod
