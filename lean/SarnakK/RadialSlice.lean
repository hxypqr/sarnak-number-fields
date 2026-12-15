module

public import SarnakK.AngularLift

/-!
# Radial slices of a weight in mixed space

The slice parameter is the absolute norm. Positive dilations of the
norm-one group are closed embeddings, so restricting a compactly
supported weight gives a compactly supported function for periodization.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency Topology

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def radialSlice (W : C(V, ℂ)) (r : ℝ) : C(↥(normOne K), ℂ) where
  toFun u := W (r ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val)
  continuous_toFun := by
    have hv : Continuous (fun u : ↥(normOne K) => u.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    have hs : Continuous (fun u : ↥(normOne K) =>
        r ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val) := continuous_const.smul hv
    exact W.continuous.comp hs

theorem radialSlice_apply (W : C(V, ℂ)) (r : ℝ) (u : ↥(normOne K)) :
    radialSlice W r u = W (r ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val) := rfl

theorem normOne_closedEmbedding (K : Type) [Field K] [NumberField K] :
    IsClosedEmbedding (fun u : ↥(normOne K) => u.val.val) := by
  have hr : Set.range (fun u : ↥(normOne K) => u.val.val) =
      {x : mixedEmbedding.mixedSpace K | mixedEmbedding.norm x = 1} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro h
      change mixedEmbedding.norm x = 1 at h
      exact ⟨⟨mixedUnit x (ne_of_eq_of_ne h one_ne_zero),h⟩, rfl⟩
  refine ⟨Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [hr]
  exact isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const

theorem radialSlice_compact (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) : HasCompactSupport (radialSlice W r) := by
  let a := r ^ (Module.finrank ℚ K : ℝ)⁻¹
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  let d : V ≃ₜ V :=
    { toFun := fun x => a • x
      invFun := fun x => a⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ ha x
      right_inv := fun x => smul_inv_smul₀ ha x
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  exact (hW.comp_homeomorph d).comp_isClosedEmbedding (normOne_closedEmbedding K)

theorem norm_arch (p : 𝓞 K) :
    mixedEmbedding.norm (arch K p) = (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
  have hn : (Ideal.absNorm (Ideal.span {p}) : ℝ) = (|Algebra.norm ℚ (p : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
      Rat.cast_intCast, ← Int.natCast_natAbs, Int.cast_natCast]
  change mixedEmbedding.norm (mixedEmbedding K (p : K)) = _
  rw [mixedEmbedding.norm_eq_norm, hn]

theorem norm_arch_scale {Q : ℝ} (hQ : 0 < Q) (p : 𝓞 K) :
    mixedEmbedding.norm (Q⁻¹ • arch K p) =
      (Ideal.absNorm (Ideal.span {p}) : ℝ) / Q ^ Module.finrank ℚ K := by
  rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hQ), inv_pow, norm_arch,
    div_eq_mul_inv, mul_comm]

theorem radialSlice_arch (W : C(V, ℂ)) {Q : ℝ} (hQ : 0 < Q) (p : 𝓞 K) (hp : p ≠ 0) :
    radialSlice W (mixedEmbedding.norm (Q⁻¹ • arch K p)) (direction (arch K p)) =
      W (Q⁻¹ • arch K p) := by
  have hn : mixedEmbedding.norm (arch K p) ≠ 0 := by
    rw [norm_arch]
    exact Nat.cast_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hp))
  change W (radius (Q⁻¹ • arch K p) • (direction (arch K p)).val.val) = _
  rw [direction_val hn, radius_smul (inv_pos.mpr hQ), smul_smul, mul_assoc,
    mul_inv_cancel₀ (radius_pos hn).ne', mul_one]

theorem radialSlice_ideal (W : C(V, ℂ)) {Q : ℝ} (hQ : 0 < Q) (p : 𝓞 K) (hp : p ≠ 0) :
    radialSlice W ((Ideal.absNorm (Ideal.span {p}) : ℝ) / Q ^ Module.finrank ℚ K)
      (direction (arch K p)) = W (Q⁻¹ • arch K p) := by
  rw [← norm_arch_scale hQ, radialSlice_arch W hQ p hp]

end SarnakK.Hecke
