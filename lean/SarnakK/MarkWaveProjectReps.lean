module

public import SarnakK.MarkWaveQuotMetric
public import SarnakK.HeckeBridgeNormalizeTest

/-!
# Bounded representatives descend to the metric quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField
open scoped Classical BigOperators

variable {G H : Type} [Group G] [Group H] [PseudoMetricSpace G]
    {Γ : Subgroup G} {Λ : Subgroup H} {m k r : ℕ}

def SectionBound.enlarge (a : SectionBound Γ r m) (hm : m ≤ k) : SectionBound Γ r k where
  rep := a.rep
  lift := a.lift
  label := a.label
  norm := a.norm
  dist_le _ _ := (a.dist_le _ _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm) (norm_nonneg _))

theorem Representatives.enlarge (a : Representatives Γ m) (hm : m ≤ k) :
    Representatives Γ k := by
  intro x
  obtain ⟨b,z,hz,he,hb,hd⟩ := a x
  exact ⟨b,z,hz,he,hb.trans (Nat.cast_le.mpr hm),fun y w => (hd y w).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) dist_nonneg)⟩

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem CentralMap.representatives (c : CentralMap Γ Λ) (h : Representatives Γ m)
    (hm : 0 < m) : let _ := c.quotMetric; Representatives Λ m := by
  intro _ x
  obtain ⟨x,rfl⟩ := c.onto x
  obtain ⟨a,z,hz,he,ha,hd⟩ := h x
  refine ⟨c.π a,c.π z,c.maps z hz,by rw [he,map_mul],?_,?_⟩
  · rw [← map_one c.π]
    exact (c.upper 1 a).trans ha
  intro y w
  rw [← div_le_iff₀' (Nat.cast_pos.mpr hm)]
  apply c.lower
  rintro b d rfl rfl
  rw [div_le_iff₀' (Nat.cast_pos.mpr hm),← map_mul,← map_mul]
  exact (c.upper _ _).trans (hd _ _)

end SarnakK.PrimeTransfer.MarkWave.Lifting
