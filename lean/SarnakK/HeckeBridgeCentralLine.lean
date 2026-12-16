module

public import SarnakK.HeckeBridgeCircleNorm

/-!
# The central circle acts on the right-lattice quotient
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

structure CentralLine (Γ : Subgroup G) where
  z : ℝ → G
  zero : z 0 = 1
  add : ∀ t u, z (t+u) = z t * z u
  central : ∀ t x, z t * x = x * z t
  integral : ∀ n : ℤ, z n ∈ Γ

namespace CentralLine
variable (Z : CentralLine Γ)

def move (t : 𝕋) (x : G ⧸ Γ) : G ⧸ Γ :=
  QuotientGroup.mk (Z.z (equivIco 1 0 t).val * x.out)

theorem move_mk (t : ℝ) (x : G) :
    Z.move (t:𝕋) (x : G ⧸ Γ) = ((Z.z t * x : G) : G ⧸ Γ) := by
  let u := (equivIco 1 0 (t:𝕋)).val
  have he : ((u-t:ℝ) : 𝕋) = 0 := by
    rw [coe_sub,show (u:𝕋) = (t:𝕋) from coe_equivIco,sub_self]
  obtain ⟨n,hn⟩ := (coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one] at hn
  have hu : u = t + n := by linarith only [hn]
  have hx : ((Z.z u * (x : G ⧸ Γ).out : G) : G ⧸ Γ) = ((Z.z u*x : G) : G ⧸ Γ) :=
    QuotientGroup.mk_mul_left_cancel_iff.mpr (QuotientGroup.out_eq' (x : G ⧸ Γ))
  refine hx.trans ?_
  rw [hu,Z.add,mul_assoc,Z.central (n:ℝ) x,← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ (Z.integral n)

def shift : CircleShift (G ⧸ Γ) where
  act := Z.move
  zero := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    simpa only [AddCircle.coe_zero,Z.zero,one_mul] using Z.move_mk 0 y
  add := by
    intro t u x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a,rfl,_⟩ := circle_representative t
    obtain ⟨b,rfl,_⟩ := circle_representative u
    rw [← coe_add,Z.move_mk,Z.move_mk,Z.move_mk,Z.add,mul_assoc]

theorem act_coe (t : ℝ) (x : G) :
    Z.shift.act (t:𝕋) (x : G ⧸ Γ) = ((Z.z t * x : G) : G ⧸ Γ) := Z.move_mk t x

end CentralLine
end Lifting
end SarnakK.PrimeTransfer.MarkWave
