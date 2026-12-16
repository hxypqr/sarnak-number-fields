module

public import SarnakK.OrbitWindow

/-!
# A linear action for the twisted translation

An extra complex coordinate records the inverse angular character.
Powers of a single multiplier in the product algebra then encode
both the archimedean translation and the twist.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def orbitMultiplier (τ : ↥(normOne K) →ₜ* Circle) : ↥(normOne K) →* ℂ × V where
  toFun u := (((τ⁻¹) u : ℂ), u.val.val)
  map_one' := by
    apply Prod.ext
    · change ((τ⁻¹) 1 : ℂ) = 1
      rw [map_one,Circle.coe_one]
    · rfl
  map_mul' u v := by
    apply Prod.ext
    · change ((τ⁻¹) (u*v) : ℂ) = ((τ⁻¹) u : ℂ) * ((τ⁻¹) v : ℂ)
      rw [map_mul,Circle.coe_mul]
    · rfl

def orbitStart (τ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (u : ↥(normOne K)) :
    ℂ × V :=
  (((τ⁻¹) u : ℂ), t ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val)

def orbitWeight (W : C(V, ℂ)) (p : ℂ × V) : ℂ := p.1 * W p.2

theorem orbitStart_mul (τ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (u v : ↥(normOne K)) :
    orbitStart τ t (u * v) = orbitMultiplier τ u * orbitStart τ t v := by
  apply Prod.ext
  · change ((τ⁻¹) (u * v) : ℂ) = ((τ⁻¹) u : ℂ) * ((τ⁻¹) v : ℂ)
    rw [map_mul,Circle.coe_mul]
  · change t ^ (Module.finrank ℚ K : ℝ)⁻¹ • (u.val.val * v.val.val) =
      u.val.val * (t ^ (Module.finrank ℚ K : ℝ)⁻¹ • v.val.val)
    rw [mul_smul_comm]

theorem orbit_identity (W : C(V, ℂ)) (τ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (a x : ↥(normOne K)) (e : (𝓞 K)ˣ) (j : ℕ) :
    CompactFourier.wave τ⁻¹ (a ^ j * x * normUnits K e) *
        radialSlice W t (a ^ j * x * normUnits K e) =
      orbitWeight W (orbitMultiplier τ a ^ j * orbitStart τ t (x * normUnits K e)) := by
  rw [← map_pow,← orbitStart_mul,← mul_assoc]
  rfl

theorem orbitStart_bound (τ : ↥(normOne K) →ₜ* Circle) {t R B : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (u : ↥(normOne K)) (hu : ‖u.val.val‖ ≤ B) :
    ‖orbitStart τ t u‖ ≤ max 1 (R ^ (Module.finrank ℚ K : ℝ)⁻¹ * B) := by
  change max ‖((τ⁻¹) u : ℂ)‖ ‖t ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val‖ ≤ _
  rw [Circle.norm_coe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact max_le_max le_rfl (mul_le_mul (Real.rpow_le_rpow ht.le htR (by positivity)) hu
    (norm_nonneg _) (Real.rpow_nonneg (ht.le.trans htR) _))

theorem orbitMultiplier_bound (τ : ↥(normOne K) →ₜ* Circle) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖)
    (a : ↥(normOne K)) (ha : ‖a.val.val - 1‖ ≤ 1) :
    ‖orbitMultiplier τ a - 1‖ ≤ 2 ∧
    ‖orbitMultiplier τ a - 1‖ ≤ C * ‖a.val.val - 1‖ := by
  change max ‖((τ⁻¹) a : ℂ) - 1‖ ‖a.val.val - 1‖ ≤ 2 ∧
    max ‖((τ⁻¹) a : ℂ) - 1‖ ‖a.val.val - 1‖ ≤ C * ‖a.val.val - 1‖
  refine ⟨max_le ?_ (ha.trans (by norm_num)),max_le (hc a) (le_mul_of_one_le_left
    (norm_nonneg _) hC)⟩
  refine (norm_sub_le _ _).trans ?_
  rw [Circle.norm_coe,norm_one]
  norm_num

end SarnakK.Hecke
