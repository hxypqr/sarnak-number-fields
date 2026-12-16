module

public import SarnakK.QuotientCharacter
public import SarnakK.CharBridgeRay
public import SarnakK.IdealPair

/-!
# Resolving a single residue by characters on its orbit
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke ColourMatrix Frequency

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ResidueProjection

variable {R : Type} [CommRing R]

abbrev dual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

@[instance_reducible] def dualType (G : Type) [CommGroup G] [Fintype G] :
    Fintype (dual G) := inferInstance

theorem dual_norm {G : Type} [CommGroup G] [Fintype G] (ψ : dual G) (g : G) :
    ‖ψ (Additive.ofMul g)‖ = 1 := ψ.norm_apply _

theorem dual_sum {G : Type} [CommGroup G] [Fintype G] (g : G) :
    (∑ ψ : dual G, ψ (Additive.ofMul g)) =
      if g = 1 then (Fintype.card (dual G) : ℂ) else 0 := by
  rw [AddChar.sum_apply_eq_ite,AddChar.card_eq]
  have he : Additive.ofMul g = 0 ↔ g = 1 := Iff.rfl
  simp only [he]

abbrev orbitCharacter (a : R) := dual (Rˣ ⧸ MulAction.stabilizer Rˣ a)

def factor (a : R) (ψ : orbitCharacter a) (x : R) : ℂ :=
  if h : ∃ g : Rˣ, g • a = x then
    ψ (Additive.ofMul ((QuotientGroup.mk' (MulAction.stabilizer Rˣ a) h.choose)⁻¹))
  else 0

theorem factor_unit (a : R) (ψ : orbitCharacter a) (g : Rˣ) :
    factor a ψ (g • a) = quotientCharacter (MulAction.stabilizer Rˣ a) ψ g.val := by
  have h : ∃ t : Rˣ, t • a = g • a := ⟨g,rfl⟩
  rw [factor,dite_eq_left h,quotientCharacter_unit]
  have he : QuotientGroup.mk' (MulAction.stabilizer Rˣ a) h.choose =
      QuotientGroup.mk' (MulAction.stabilizer Rˣ a) g := by
    apply QuotientGroup.eq.mpr
    rw [MulAction.mem_stabilizer_iff,mul_smul]
    exact (congrArg (h.choose⁻¹ • ·) h.choose_spec.symm).trans (inv_smul_smul _ _)
  rw [he]

theorem factor_mul (a : R) (ψ : orbitCharacter a) (g : Rˣ) (x : R) :
    factor a ψ (g.val*x) =
      quotientCharacter (MulAction.stabilizer Rˣ a) ψ g.val * factor a ψ x := by
  change factor a ψ (g • x) = _
  by_cases hx : ∃ t : Rˣ, t • a = x
  · obtain ⟨t,rfl⟩ := hx
    rw [← mul_smul,factor_unit,factor_unit,Units.val_mul,map_mul]
  have hg : ¬∃ t : Rˣ, t • a = g • x := by
    rintro ⟨t,ht⟩
    exact hx ⟨g⁻¹*t,by rw [mul_smul,ht,inv_smul_smul]⟩
  rw [factor,dite_eq_right hg,factor,dite_eq_right hx,mul_zero]

variable {a : R} [Fintype (Rˣ ⧸ MulAction.stabilizer Rˣ a)]

@[instance_reducible] def orbitType (a : R) [Fintype (Rˣ ⧸ MulAction.stabilizer Rˣ a)] :
    Fintype (orbitCharacter a) := dualType _

attribute [local instance] orbitType

theorem factor_norm (ψ : orbitCharacter a) (x : R) : ‖factor a ψ x‖ ≤ 1 := by
  unfold factor
  split
  · rw [dual_norm ψ]
  simp

theorem factor_sum (x : R) :
    (∑ ψ : orbitCharacter a, factor a ψ x) =
      (Fintype.card (orbitCharacter a):ℂ) * (if x = a then 1 else 0) := by
  by_cases hx : ∃ t : Rˣ, t • a = x
  · obtain ⟨t,rfl⟩ := hx
    simp_rw [factor_unit,quotientCharacter_unit]
    rw [dual_sum]
    have he : (QuotientGroup.mk' (MulAction.stabilizer Rˣ a) t)⁻¹ = 1 ↔
        t • a = a := by
      rw [inv_eq_one]
      exact (QuotientGroup.eq_one_iff t).trans MulAction.mem_stabilizer_iff
    simp only [he,mul_ite,mul_one,mul_zero]
  have hh : x ≠ a := fun h => hx ⟨1,by rw [one_smul,h]⟩
  simp [factor,hx,hh]

end ResidueProjection
end SarnakK.PrimeTransfer
