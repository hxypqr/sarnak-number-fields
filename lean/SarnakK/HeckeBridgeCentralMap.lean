module

public import SarnakK.HeckeBridgeCentralLine

/-!
# Lifting central fibres through a projected lattice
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

open Vertical AddCircle
local notation "𝕋" => AddCircle (1:ℝ)
variable {Γ : Subgroup G} {Λ : Subgroup H}

structure CentralMap (Γ : Subgroup G) (Λ : Subgroup H) where
  line : CentralLine Γ
  π : G →* H
  onto : Function.Surjective π
  maps : ∀ x ∈ Γ, π x ∈ Λ
  lifts : ∀ y ∈ Λ, ∃ x ∈ Γ, π x = y
  kernel : ∀ x, π x = 1 ↔ ∃ t, line.z t = x

namespace CentralMap
variable (c : CentralMap Γ Λ)

def proj : G ⧸ Γ → H ⧸ Λ :=
  Quotient.map' c.π (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa only [map_mul,map_inv] using c.maps _ h)

theorem proj_mk (x : G) :
    c.proj (x : G ⧸ Γ) = (c.π x : H ⧸ Λ) := rfl

theorem proj_onto : Function.Surjective c.proj := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g,rfl⟩ := c.onto x
  exact ⟨g,rfl⟩

theorem cover {x y : G ⧸ Γ} (h : c.proj x = c.proj y) :
    ∃ t : 𝕋, c.line.shift.act t x = y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  rw [proj_mk,proj_mk,QuotientGroup.eq] at h
  obtain ⟨z,hz,he⟩ := c.lifts _ h
  have ha : c.π (b*z⁻¹*a⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,map_inv,he]
    group
  obtain ⟨t,ht⟩ := (c.kernel _).mp ha
  refine ⟨t,?_⟩
  rw [c.line.act_coe,ht,inv_mul_cancel_right]
  exact QuotientGroup.mk_mul_of_mem _ (Γ.inv_mem hz)

def descend (F : G ⧸ Γ → ℝ) (x : H ⧸ Λ) :=
  c.line.shift.average F (c.proj_onto x).choose

theorem descend_proj (F : G ⧸ Γ → ℝ) (x : G ⧸ Γ) :
    c.descend F (c.proj x) = c.line.shift.average F x := by
  obtain ⟨t,he⟩ := c.cover (c.proj_onto (c.proj x)).choose_spec
  exact (c.line.shift.invariant F t _).symm.trans (congrArg (c.line.shift.average F) he)

end CentralMap
end Lifting
end SarnakK.PrimeTransfer.MarkWave
