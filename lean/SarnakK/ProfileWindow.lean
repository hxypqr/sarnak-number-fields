module

public import SarnakK.ProfileBounds

/-!
# A uniform finite sum for the radial profile

The absolute norm is bounded away from zero on the support, so its
projection to the norm-one group is compact. On a compact set of
representatives a single finite set of units therefore suffices for
every positive radial parameter and every twist.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem compact_direction_support (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) (h : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z) :
    IsCompact (direction '' tsupport W) := by
  have hc : IsCompact (tsupport W) := hW
  have hs : tsupport W ⊆ {z : V | r ≤ mixedEmbedding.norm z} :=
    closure_minimal (fun z hz => h z hz)
      (isClosed_le continuous_const (mixedEmbedding.continuous_norm K))
  refine hc.image_of_continuousOn ?_
  intro z hz
  exact (direction_continuousAt (hr.trans_le (hs hz)).ne').continuousWithinAt

theorem radialSlice_window (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) (h : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    {A : Set ↥(normOne K)} (hA : IsCompact A) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ t : ℝ, 0 < t → ∀ x ∈ A, ∀ e ∉ E,
      radialSlice W t (x * normUnits K e) = 0 := by
  have hc := compact_direction_support W hW hr h
  have he := normUnits_finite (hA.inv.mul hc)
  refine ⟨he.toFinset, ?_⟩
  intro t ht x hx e hne
  by_contra hval
  rw [radialSlice_apply] at hval
  have hm : x * normUnits K e ∈ direction '' tsupport W := by
    refine ⟨_, subset_tsupport W hval, ?_⟩
    rw [direction_smul (Real.rpow_pos_of_pos ht _), direction_normOne]
  have hp := Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hm
  rw [inv_mul_cancel_left] at hp
  exact hne (he.mem_toFinset.mpr hp)

theorem radialProfile_window (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (hr : 0 < r) (h : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    {A : Set ↥(normOne K)} (hA : IsCompact A) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ τ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ, ∀ x ∈ A,
      radialProfile τ W hW t (QuotientGroup.mk x) =
        ∑ e ∈ E, CompactFourier.wave τ⁻¹ (x * normUnits K e) *
          (if 0 < t then radialSlice W t (x * normUnits K e) else 0) := by
  obtain ⟨E,hE⟩ := radialSlice_window W hW hr h hA
  refine ⟨E, ?_⟩
  intro τ t x hx
  by_cases ht : 0 < t
  · simp only [radialProfile, dite_eq_left ht, ite_eq_left ht]
    change (∑' e : (𝓞 K)ˣ, CompactFourier.wave τ⁻¹ (x * normUnits K e) *
      radialSlice W t (x * normUnits K e)) = _
    apply tsum_eq_sum
    intro e he
    rw [hE t ht x hx e he, mul_zero]
  · simp [radialProfile, ht]

theorem radialProfile_zero_of_lt (W : C(V, ℂ)) (hW : HasCompactSupport W)
    {r : ℝ} (h : ∀ z, W z ≠ 0 → r ≤ mixedEmbedding.norm z)
    (τ : ↥(normOne K) →ₜ* Circle) {t : ℝ} (ht : t < r) :
    radialProfile τ W hW t = 0 := by
  unfold radialProfile
  split
  next hp =>
    have hz (u : ↥(normOne K)) : radialSlice W t u = 0 := by
      rw [radialSlice_apply]
      by_contra hu
      have hs := h _ hu
      rw [radialSlice_norm hp.le u] at hs
      exact ht.not_ge hs
    apply ContinuousMap.ext
    intro a
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (normUnits K).range a
    change (∑' e : (𝓞 K)ˣ, CompactFourier.wave τ⁻¹ (u * normUnits K e) *
      radialSlice W t (u * normUnits K e)) = 0
    simp [hz]
  next => rfl

end SarnakK.Hecke
