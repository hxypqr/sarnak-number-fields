module

public import SarnakK.MarkWaveQuotMetric
public import SarnakK.HeckeBridgeCentralBundle
public import SarnakK.HeckeBridgeTransport

/-!
# Canonical quotient of a bundle by one central line

Projecting the full path subgroup makes every orbit lift. The base
map factors through the quotient by the kernel hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField
open scoped Classical BigOperators

variable {G B : Type} [Group G] [Group B] {Γ : Subgroup G}

namespace CentralLine

variable (c : CentralLine Γ)

theorem neg (t : ℝ) : c.z (-t) = (c.z t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← c.add,neg_add_cancel,c.zero]

def subgroup : Subgroup G where
  carrier := Set.range c.z
  one_mem' := ⟨0,c.zero⟩
  inv_mem' := by
    rintro x ⟨t,rfl⟩
    exact ⟨-t,c.neg t⟩
  mul_mem' := by
    rintro x y ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,c.add s t⟩

instance normal : c.subgroup.Normal where
  conj_mem := by
    rintro _ ⟨t,rfl⟩ g
    exact ⟨t,by rw [← c.central,mul_inv_cancel_right]⟩

def projected : Subgroup (G ⧸ c.subgroup) := Γ.map (QuotientGroup.mk' c.subgroup)

def quotientMap : CentralMap Γ c.projected where
  line := c
  π := QuotientGroup.mk' c.subgroup
  onto := QuotientGroup.mk'_surjective _
  maps x hx := ⟨x,hx,rfl⟩
  lifts _ h := h
  kernel x := QuotientGroup.eq_one_iff x

end CentralLine

namespace Bundle

variable {K : Type} [Field K] {H : Type} [Group H]
    (S : Bundle K G B) (c : CentralLine S.Γ)

def mapPaths (π : G →* H) : (𝓞 K → G) →* (𝓞 K → H) where
  toFun f := π ∘ f
  map_one' := funext fun _ => π.map_one
  map_mul' _ _ := funext fun _ => π.map_mul _ _

def reduce (hk : ∀ t, S.φ (c.z t) = 1) : Bundle K (G ⧸ c.subgroup) B where
  Γ := c.projected
  φ := QuotientGroup.lift c.subgroup S.φ (by
    rintro _ ⟨t,rfl⟩
    exact hk t)
  paths := S.paths.map (mapPaths c.quotientMap.π)
  base := S.base
  rank := S.rank - 1

theorem reduce_data (hk : ∀ t, S.φ (c.z t) = 1) (hp : 0 < S.rank)
    (hc : ∀ t, (fun _ => c.z t) ∈ S.paths) :
    QuotientData S (S.reduce c hk) c.quotientMap where
  projection _ := rfl
  base := rfl
  forward f hf := ⟨f,hf,rfl⟩
  sectionPath := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,fun _ => rfl⟩
  constants := hc
  smaller := Nat.sub_lt hp Nat.one_pos

theorem reduce_base (hk : ∀ t, S.φ (c.z t) = 1) (hs : S.Projected S.base) :
    (S.reduce c hk).Projected (S.reduce c hk).base := by
  obtain ⟨f,hf,he⟩ := hs
  exact ⟨_,⟨f,hf,rfl⟩,he⟩

theorem reduce_injective (hk : ∀ t, S.φ (c.z t) = 1)
    (he : ∀ x, S.φ x = 1 → ∃ t, c.z t = x) :
    Function.Injective (S.reduce c hk).φ := by
  intro x y h
  obtain ⟨x,rfl⟩ := c.quotientMap.onto x
  obtain ⟨y,rfl⟩ := c.quotientMap.onto y
  change S.φ x = S.φ y at h
  exact QuotientGroup.eq.mpr (he _ (by rw [map_mul,map_inv,h,inv_mul_cancel]))

end Bundle
end SarnakK.PrimeTransfer.MarkWave.Lifting
