module

public import SarnakK.HeckeBridgeSubgroupSmooth
public import SarnakK.HeckeBridgeFlagProjection

/-!
# Realizing every lift of a fixed projected subgroup from two size bounds
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport

/-- Sizes are measured on lifts in adapted coordinates. The kernel
coordinates can be set to zero by a section of the flag. -/
def projectedSizes (F : Flag e S d k s) (N W q : ℕ) : Sizes (𝓞 K → B) where
  smooth x := ∃ f ∈ S.paths, (∀ t, S.φ (f t) = x t) ∧ GridValues e F.space.coord N W f
  rational x := ∃ f ∈ S.paths, (∀ t, S.φ (f t) = x t) ∧ RationalPath F.space.coord q f

namespace SubgroupModel
variable {b C W Z r z q : ℕ} (y : SubgroupModel F b)
    [IsIsometricSMul Gᵐᵒᵖ G]

theorem bounds (ha : F.Arithmetic)
    (hc : InverseAt e (2^i) P C) (hh : s+1 ≤ h)
    (hl : embeddingLip dK k s b C (scaleCost dK s k Q C u D) Z ≤ L)
    (hq : 0 < q) (hd : rationalBound s k Q u ∣ q) (hr : r ∣ q) (hz : z ∣ q) :
    (y.candidate q L).Bounds e P (2^i*h) (F.Restored h Q C u D)
      (F.projectedSizes h (scaleCost dK s k Q C u D) (rationalBound s k Q u))
      (F.projectedSizes (2^i*h) W r) (y.V.projectedSizes h Z z) where
  unique_projection := F.unique_projection
  graded := F.grades
  denominator := hq
  laws := y.laws ha
  map := y.inclusion
  zero := fun j => congrFun y.arithmetic.law.zero j
  smooth_proj f hf h := ⟨f,hf,fun _ => rfl,h⟩
  rat_proj f hf h := ⟨f,hf,fun _ => rfl,h⟩
  rat_bound := by
    intro f _ h m a c he
    exact (h he).enlarge hd
  smooth_image := by
    rintro x ⟨f,hf,he,_⟩
    exact ⟨f,hf,he⟩
  global_rat := by
    rintro x ⟨f,hf,he,h⟩
    exact ⟨f,hf,he,fun h' => (h h').enlarge hr⟩
  lift_rat := by
    rintro x _ ⟨f,hf,he,h⟩
    exact ⟨f,hf,he,fun h' => (h h').enlarge hz⟩
  lift_smooth := by
    rintro x _ ⟨f,hf,he,h⟩
    refine ⟨f⁻¹,y.T.paths.inv_mem hf,fun t => ?_,?_⟩
    · change y.T.φ (f t)⁻¹ = _
      rw [map_inv,he]
    intro ε _ hε a r _ E hE ht
    exact y.smooth_extension ha hc hh hl hE hε h ht

end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
