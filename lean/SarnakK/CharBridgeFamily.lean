module

public import SarnakK.OrbitBound
public import SarnakK.CharBridgeSmoothStep
public import SarnakK.CharBridgeBand

/-! # Uniform supports for every radial derivative and angular translate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open scoped Pointwise

structure ProfileFamily (W : ℕ → C(V,ℂ)) (S : Set V) : Prop where
  smooth : PolySmooth (fun u => ⇑(W u))
  compact : IsCompact S
  nz : ∀ z ∈ S, mixedEmbedding.norm z ≠ 0
  support : ∀ u z, W u z ≠ 0 → z ∈ S

namespace ProfileFamily
variable {W : ℕ → C(mixedEmbedding.mixedSpace K,ℂ)} {S : Set (mixedEmbedding.mixedSpace K)} (h : ProfileFamily W S)
include h

theorem compact_test (u : ℕ) : HasCompactSupport (W u) :=
  h.compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz => h.support u z hz) h.compact.isClosed)

theorem window {A : Set ↥(normOne K)} (hA : IsCompact A) (k : ℕ) :
    ∃ E : Finset (𝓞 K)ˣ, ∀ u : ℕ, ∀ x ∈ A, ∀ a : ↥(normOne K), ‖a.val.val - 1‖ ≤ 1 →
      ∀ j : ℕ, j ≤ k → ∀ t : ℝ, 0 < t → ∀ τ : ↥(normOne K) →ₜ* Circle,
      radialProfile τ (W u) (h.compact_test u) t (QuotientGroup.mk (a ^ j * x)) =
        ∑ e ∈ E, CompactFourier.wave τ⁻¹ (a ^ j * x * normUnits K e) *
          radialSlice (W u) t (a ^ j * x * normUnits K e) := by
  obtain ⟨Y,hY,hmem⟩ := orbit_compact hA k
  have hc : IsCompact (direction '' S) := h.compact.image_of_continuousOn
    (fun z hz => (direction_continuousAt (h.nz z hz)).continuousWithinAt)
  have he := normUnits_finite (hY.inv.mul hc)
  refine ⟨he.toFinset,?_⟩
  intro u x hx a ha j hj t ht τ
  rw [radialProfile,dite_eq_left ht]
  change (∑' e : (𝓞 K)ˣ, CompactFourier.wave τ⁻¹ (a ^ j * x * normUnits K e) *
    radialSlice (W u) t (a ^ j * x * normUnits K e)) = _
  apply tsum_eq_sum
  intro e hne
  suffices hz : radialSlice (W u) t (a ^ j * x * normUnits K e) = 0 by rw [hz,mul_zero]
  by_contra hval
  rw [radialSlice_apply] at hval
  have hm : a ^ j * x * normUnits K e ∈ direction '' S := by
    refine ⟨_, h.support u _ hval, ?_⟩
    rw [direction_smul (Real.rpow_pos_of_pos ht _), direction_normOne]
  have hp := Set.mul_mem_mul (Set.inv_mem_inv.mpr (hmem x hx a ha j hj)) hm
  rw [inv_mul_cancel_left] at hp
  exact hne (he.mem_toFinset.mpr hp)

end ProfileFamily
end SarnakK.Hecke