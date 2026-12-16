module

public import SarnakK.SignBridgeMesh
public import SarnakK.Field
public import SarnakK.OuterBox

/-!
# A regular window of starts at every dyadic side

The outer domain is independent of the candidate and the selected
side. Its natural volume is the radius to the field degree. This
cancels the small factor in the normalized harmonic coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

structure Domain (K : Type) [Field K] [NumberField K] (L : ℝ) where
  A : ℝ → Finset (𝓞 K)
  reg : RegularWindows A (fun R => R^(Module.finrank ℚ K))
  cover : ∀ᶠ R : ℝ in atTop, annulus K (2*L) R ⊆ A R

theorem domain_exists (e : Coordinates K) {L : ℝ} (hL : 1 < L) :
    Nonempty (Domain K L) := by
  obtain ⟨V,hV,hb,hs⟩ := annulus_cover e (2*L) (by linarith only [hL])
  exact ⟨⟨region e V,regular_region e V hV hb,hs⟩⟩

namespace Domain

variable {L : ℝ} (D : Domain K L) {Y : ℝ → ℝ} {h : ℕ}

theorem regular (hY : Tendsto Y atTop atTop) :
    RegularWindows (fun X => D.A (Y X)) (fun X => (Y X)^dK) := by
  obtain ⟨B,hB,hm⟩ := D.reg.mass
  exact ⟨hY.eventually D.reg.pos,⟨B,hB,hY.eventually hm⟩,
    fun i δ hδ => hY.eventually (D.reg.shift i δ hδ)⟩

theorem cap (C : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop,
      (scale K C R)^2 * ((D.A R).card + R^dK) ≤ B := by
  obtain ⟨M,hM,hm⟩ := D.reg.mass
  refine ⟨2*C^2 * (M+1),by positivity,?_⟩
  filter_upwards [hm,eventually_gt_atTop 0] with R hR hr
  rw [scale,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (add_le_add hR le_rfl) (by positivity)).trans_eq (by
    rw [← add_one_mul,div_mul_eq_mul_div,mul_assoc]
    field_simp)

theorem bases (hh : 0 < h) (hY : Tendsto Y atTop atTop) :
    ∀ᶠ X : ℝ in atTop, gridBases (D.A (h*Y X)) h L (Y X) := by
  have ht : Tendsto (fun X => h*Y X) atTop atTop := hY.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually D.cover] with X hs y
  apply hs
  apply mem_annulus.mpr
  intro φ
  rw [radial_shift]
  have hy := mem_annulus.mp y.property φ
  exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hy.1 (by positivity),
    by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hy.2 (by positivity)⟩

end Domain
end SarnakK.WeightedDescent.Harmonic
