module

public import SarnakK.PrimeExpansion

/-!
# Support of the radial Fourier coefficients

Every term in the twisted period at a fixed positive radius parameter
samples the same absolute norm. The support bound therefore passes
through both the unit sum and the Fourier integral for any measure.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace SarnakK.Hecke
open NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K]

theorem radialSlice_norm {x : ℝ} (hx : 0 ≤ x) (u : ↥(normOne K)) :
    mixedEmbedding.norm (x ^ (Module.finrank ℚ K : ℝ)⁻¹ • u.val.val) = x := by
  have hu : mixedEmbedding.norm u.val.val = 1 := u.property
  rw [mixedEmbedding.norm_smul, abs_of_nonneg (Real.rpow_nonneg hx _), hu, mul_one,
    Real.rpow_inv_natCast_pow hx Module.finrank_pos.ne']

variable [MeasurableSpace (AngQuot K)]

theorem radialCoeff_support (μ : Measure (AngQuot K)) (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(mixedEmbedding.mixedSpace K, ℂ)) (hW : HasCompactSupport W) {r R : ℝ}
    (h : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Set.Icc r R) (ν : AngMode K)
    (x : ℝ) (hx : radialCoeff μ τ W hW ν x ≠ 0) : x ∈ Set.Icc r R := by
  by_contra hn
  apply hx
  unfold radialCoeff
  split
  next hp =>
    have hz (u : ↥(normOne K)) : radialSlice W x u = 0 := by
      rw [radialSlice_apply]
      by_contra hu
      have hs := h _ hu
      rw [radialSlice_norm hp.le u] at hs
      exact hn hs
    have ht (a : AngQuot K) :
        twistedPeriod τ (radialSlice W x) (radialSlice_compact W hW hp) a = 0 := by
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range a
      change (∑' e : (𝓞 K)ˣ, CompactFourier.wave τ⁻¹ (u * normUnits K e) *
        radialSlice W x (u * normUnits K e)) = 0
      simp [hz]
    simp [CompactFourier.coeff, ht]
  next => rfl

end SarnakK.Hecke
