module

public import SarnakK.RaisingBridgeShape

/-!
# The address set of a profile window

Profiles are bounded above and below by fixed constants. A scalar
annulus therefore provides a finite set on which to impose the
individual inequalities at the infinite places.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def shapeSet (r : InfinitePlace K → ℝ) (R W Y : ℝ) :=
  (annulus K (R*W) Y).filter (WithinProfile r W Y)

variable {r : InfinitePlace K → ℝ} {R W W' Y : ℝ} {x : 𝓞 K}

theorem shapeSet_subset (r : InfinitePlace K → ℝ) (R W Y : ℝ) :
    shapeSet r R W Y ⊆ annulus K (R*W) Y := Finset.filter_subset _ _

theorem mem_shapeSet (hr : ProfileBound r R) (hW : 0 < W) (hY : 0 ≤ Y) :
    x ∈ shapeSet r R W Y ↔ WithinProfile r W Y x :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨h.annulus hr hW hY,h⟩⟩

theorem shapeSet_mono (hr : ProfileBound r R) (hW : 0 < W) (hw : W ≤ W') (hY : 0 ≤ Y) :
    shapeSet r R W Y ⊆ shapeSet r R W' Y := by
  intro x hx
  exact (mem_shapeSet hr (hW.trans_le hw) hY).mpr
    (((mem_shapeSet hr hW hY).mp hx).widen hW hw)

theorem shapeSet_one (hR : 1 ≤ R) (hW : 0 < W) (hY : 0 ≤ Y) :
    shapeSet (1 : InfinitePlace K → ℝ) R W Y = annulus K W Y := by
  have h : ProfileBound (1 : InfinitePlace K → ℝ) R :=
    fun _ => ⟨inv_le_one_of_one_le₀ hR,hR⟩
  ext x
  exact (mem_shapeSet h hW hY).trans profile_one

theorem shape_radius_margin {a W X : ℝ} (ha : 1 < a) (hW : 1 ≤ W) (hx : 0 ≤ X)
    (u v : ℂ) (hv : ‖v‖ ≤ (1-1/a)*(X/W)) :
    (X/W ≤ ‖u‖ ∧ ‖u‖ ≤ W*X →
      X/(a*W) ≤ ‖u+v‖ ∧ ‖u+v‖ ≤ a*W*X) ∧
    (X/(W/a) ≤ ‖u+v‖ ∧ ‖u+v‖ ≤ W/a*X →
      X/W ≤ ‖u‖ ∧ ‖u‖ ≤ W*X) := by
  have ha' := zero_lt_one.trans ha
  have hW' := zero_lt_one.trans_le hW
  have h₁ : 0 ≤ 1-1/a := sub_nonneg.mpr (div_le_self zero_le_one ha.le)
  have h₂ : 1-1/a ≤ a-1 := by
    have h := div_le_self (sub_nonneg.mpr ha.le) ha.le
    rwa [sub_div,div_self ha'.ne'] at h
  have h₃ : X/W ≤ W*X := (div_le_self hx hW).trans (le_mul_of_one_le_left hx hW)
  have h₄ := hv.trans (mul_le_mul_of_nonneg_right h₂ (div_nonneg hx hW'.le))
  have h₅ := hv.trans (mul_le_mul_of_nonneg_left h₃ h₁)
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hW'.le hx))
  have hsub := norm_sub_le (u+v) v
  rw [add_sub_cancel_right] at hsub
  have hleft : (1-1/a)*(X/W) = X/W-X/(a*W) := by ring
  have hright : (1-1/a)*(W*X) = W*X-W/a*X := by ring
  have hscale : X/(W/a)=a*(X/W) := by field_simp
  constructor
  · intro h
    constructor
    · linarith only [h.1,hsub,hleft,hv]
    linarith only [h.2,h₆,norm_add_le u v]
  intro h
  constructor
  · linarith only [h.1,h₄,hscale,norm_add_le u v]
  linarith only [h.2,h₅,hright,hsub]

end SarnakK.PrimeTransfer
